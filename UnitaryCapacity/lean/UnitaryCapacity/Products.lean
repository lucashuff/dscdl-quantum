module

public import UnitaryCapacity.Stationary

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Logarithmic tangents on heterogeneous products. Matrix units
reduce the identity of complex linear functionals to a product
calculation, with no restriction on the optimizing input. -/
namespace UnitaryCapacity.Products
open Operators Channel Spectral Stationary
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {S : Type*} [Fintype S] [DecidableEq S]

theorem marked_sum {A : S → Type*} [∀ s, Fintype (A s)]
    (f g : ∀ s, A s → ℂ) (s : S) :
    (∑ i : ∀ s,A s, (∏ t, f t (i t)) * g s (i s)) =
    (∑ a, f s a * g s a) * ∏ t ∈ univ.erase s, (∑ a, f t a) := by
  let w (t : S) (a : A t) := if s=t then f t a*g t a else f t a
  have split (i : ∀ s,A s) : (∏ t, w t (i t)) = (∏ t, f t (i t)) * g s (i s) := by
    rw [← Finset.mul_prod_erase _ _ (mem_univ s),← Finset.mul_prod_erase _ (fun t => f t (i t)) (mem_univ s)]
    have h : (∏ t ∈ univ.erase s, w t (i t)) = ∏ t ∈ univ.erase s, f t (i t) := by
      apply Finset.prod_congr rfl
      intro t ht
      simp [w,Ne.symm (mem_erase.mp ht).1]
    rw [h]
    simp [w,mul_right_comm]
  simp_rw [← split]
  rw [← Fintype.prod_sum,← Finset.mul_prod_erase _ _ (mem_univ s)]
  have h : (∏ t ∈ univ.erase s, ∑ a, w t a) = ∏ t ∈ univ.erase s, ∑ a, f t a := by
    apply Finset.prod_congr rfl
    intro t ht
    simp [w,Ne.symm (mem_erase.mp ht).1]
  rw [h]
  simp [w]

theorem diag_trace {I : Type*} [Fintype I] [DecidableEq I]
    (X : Matrix I I ℂ) (q : I → ℝ) :
    (X * diagR q).trace = ∑ i, X i i * (q i:ℂ) := by
  simp [diagR,Matrix.trace,Matrix.diag]

theorem diagonal_log {A : S → Type*} [∀ t,Fintype (A t)] [∀ t,DecidableEq (A t)]
    [DecidableEq (∀ t,A t)]
    (X : ∀ t, Matrix (A t) (A t) ℂ) (p : ∀ t,A t → ℝ)
    (hp : ∀ t i, 0 < p t i) :
    (tensor X * diagR (fun i : ∀ t,A t => Real.log (∏ t, p t (i t)))).trace =
      ∑ s, (X s * diagR (Real.log ∘ p s)).trace * ∏ t ∈ univ.erase s,(X t).trace := by
  rw [diag_trace]
  have hl (i : ∀ t,A t) : Real.log (∏ t, p t (i t)) = ∑ t, Real.log (p t (i t)) :=
    Real.log_prod fun t _ => (hp t _).ne'
  simp only [hl,Complex.ofReal_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [diag_trace]
  exact marked_sum (fun t i => X t i i) (fun t i => (Real.log (p t i):ℂ)) s

section Logarithm
variable {A : S → Type*} [∀ t,Fintype (A t)] [∀ t,DecidableEq (A t)]
  [DecidableEq (∀ t,A t)]

theorem log_trace (X : ∀ t, Matrix (A t) (A t) ℂ)
    {Y : ∀ t, Matrix (A t) (A t) ℂ} (hy : ∀ t, (Y t).PosDef) :
    (tensor X * cfc Real.log (tensor Y)).trace =
      ∑ s, (X s * cfc Real.log (Y s)).trace * ∏ t ∈ univ.erase s,(X t).trace := by
  let U t := (hy t).1.eigenvectorUnitary.val
  let p t := (hy t).1.eigenvalues
  have hu (t) : (U t)ᴴ*U t=1 := left_unitary _
  have hv (t) : U t*(U t)ᴴ=1 := right_unitary _
  have H1 : (tensor U)ᴴ*tensor U=1 := by rw [tensor_conj,tensor_mul]; simp_rw [hu,tensor_one]
  have H2 : tensor U*(tensor U)ᴴ=1 := by rw [tensor_conj,tensor_mul]; simp_rw [hv,tensor_one]
  have HD : tensor Y = tensor U * diagR (fun i => ∏ t, p t (i t)) * (tensor U)ᴴ := by
    have hd : diagR (fun i : ∀ t,A t => ∏ t, p t (i t)) =
        tensor (fun t => diagR (p t)) := by
      simp only [diagR,tensor_diag,Complex.ofReal_prod]
    rw [hd,tensor_conj,tensor_mul,tensor_mul]
    exact congrArg tensor (funext fun t => diagonalize (hy t).1)
  rw [spectral_fc H1 H2 HD,← Matrix.mul_assoc,Matrix.trace_mul_cycle,← Matrix.mul_assoc,
      tensor_conj,tensor_mul,tensor_mul]
  have hh := diagonal_log (fun t => (U t)ᴴ*X t*U t) p (fun t => (hy t).eigenvalues_pos)
  simp only [Function.comp_def]
  rw [hh]
  have ht (t) : ((U t)ᴴ*X t*U t).trace = (X t).trace := by
    rw [Matrix.trace_mul_cycle,hv,Matrix.one_mul]
  simp_rw [ht]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [fc_diag (hy s).1,← Matrix.mul_assoc (X s),Matrix.trace_mul_cycle (X s)]
  change _ = ((U s)ᴴ*X s*(U s*diagR (Real.log ∘ p s))).trace * _
  rw [← Matrix.mul_assoc ((U s)ᴴ * X s)]

omit [DecidableEq S] [∀ t,Fintype (A t)] in
theorem tensor_single (i j : ∀ t,A t) :
    tensor (fun t => Matrix.single (i t) (j t) (1:ℂ)) = Matrix.single i j 1 := by
  ext k l
  simp only [tensor,Matrix.of_apply,Matrix.single, Fintype.prod_ite_zero,
    Finset.prod_const_one,funext_iff,forall_and]

end Logarithm

variable {A B E : S → Type*} [∀ t,Fintype (A t)] [∀ t,DecidableEq (A t)]
  [∀ t,Fintype (B t)] [∀ t,DecidableEq (B t)] [∀ t,Fintype (E t)] [∀ t,DecidableEq (E t)]
  [DecidableEq (∀ t,A t)] [DecidableEq (∀ t,B t)] [DecidableEq (∀ t,E t)]

theorem product_tangent {K : ∀ t,E t → Matrix (B t) (A t) ℂ}
    {θ : ∀ t,Matrix (A t) (A t) ℂ}
    (htp : ∀ t, ∑ k, (K t k)ᴴ*K t k=1)
    (hb : ∀ t, (recv (K t) (θ t)).PosDef)
    (he : ∀ t, (env (K t) (θ t)).PosDef)
    (hs : ∀ t X, tangent (K t) (θ t) X = X.trace * (coherent (K t) (θ t):ℂ))
    (M : Matrix (∀ t,A t) (∀ t,A t) ℂ) :
    tangent (prodK K) (tensor θ) M = M.trace * (↑(∑ t, coherent (K t) (θ t)):ℂ) := by
  have hx (X : ∀ t,Matrix (A t) (A t) ℂ) :
      tangent (prodK K) (tensor θ) (tensor X) =
        (tensor X).trace * (↑(∑ t, coherent (K t) (θ t)):ℂ) := by
    rw [tangent_apply,env_tensor,recv_tensor,env_tensor,recv_tensor,
      log_trace _ he,log_trace _ hb,tensor_trace,Complex.ofReal_sum,
      Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp_rw [env_trace (htp _),recv_trace (htp _)]
    rw [← sub_mul,← tangent_apply,hs,← Finset.mul_prod_erase univ (fun t => (X t).trace)
      (mem_univ t)]
    ring
  have hu (i j : ∀ t,A t) := hx (fun s => Matrix.single (i s) (j s) 1)
  simp_rw [tensor_single] at hu
  rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum,Matrix.trace_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hm : Matrix.single i j (M i j) = M i j • Matrix.single i j (1:ℂ) := by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  rw [hm,map_smul,Matrix.trace_smul,hu]
  simp [mul_assoc]

/-- The product is a maximizer on the full state space, conditional
only on the fixed-reference comparison and the local stationarity
identity. The test matrix in the latter identity need not be a state. -/
theorem maximize {K : ∀ t,E t → Matrix (B t) (A t) ℂ}
    {θ : ∀ t,Matrix (A t) (A t) ℂ}
    (htp : ∀ t, ∑ k, (K t k)ᴴ*K t k=1)
    (hθ : ∀ t, (θ t).PosSemidef) (ht : ∀ t, (θ t).trace=1)
    (hb : ∀ t, (recv (K t) (θ t)).PosDef)
    (he : ∀ t, (env (K t) (θ t)).PosDef)
    (hs : ∀ t X, tangent (K t) (θ t) X = X.trace * (coherent (K t) (θ t):ℂ))
    (hcomp : ∀ ρ : Matrix (∀ t,A t) (∀ t,A t) ℂ, ρ.PosSemidef → ρ.trace=1 →
      rel (env (prodK K) ρ) (tensor (fun t => env (K t) (θ t))) ≤
      rel (recv (prodK K) ρ) (tensor (fun t => recv (K t) (θ t)))) :
    coherent (prodK K) (tensor θ) = ∑ t, coherent (K t) (θ t) ∧
    IsGreatest (coherent (prodK K) '' {ρ : Matrix (∀ t,A t) (∀ t,A t) ℂ | ρ.PosSemidef ∧ ρ.trace=1})
      (∑ t, coherent (K t) (θ t)) := by
  have ht' : (tensor θ).trace=1 := by rw [tensor_trace]; simp [ht]
  have heq : coherent (prodK K) (tensor θ) = ∑ t, coherent (K t) (θ t) := by
    rw [← tangent_at,product_tangent htp hb he hs,ht',one_mul,Complex.ofReal_re]
  refine ⟨heq,⟨_,⟨tensor_psd hθ,ht'⟩,heq⟩,?_⟩
  rintro _ ⟨ρ,⟨hp,hn⟩,rfl⟩
  have hc := hcomp ρ hp hn
  rw [← env_tensor,← recv_tensor] at hc
  refine (coherent_le hc).trans ?_
  rw [product_tangent htp hb he hs,hn,one_mul,Complex.ofReal_re]

end UnitaryCapacity.Products

