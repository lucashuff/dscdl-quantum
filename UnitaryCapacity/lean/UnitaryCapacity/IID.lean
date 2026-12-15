module

public import UnitaryCapacity.Operational
public import UnitaryCapacity.OneShot
public import UnitaryCapacity.Typical
public import UnitaryCapacity.Risk
public import UnitaryCapacity.Cut

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Quantitative direct coding for a square channel in an environment
eigenbasis. Output spectra may contain zeros. -/
namespace UnitaryCapacity.IID
open Operators Spectral Channel Risk Cut Coding Operational Additivity
open scoped ComplexOrder Matrix.Norms.L2Operator
open Filter Topology

theorem ceiling {x : ℝ} (hx : 0 ≤ x) :
    0 < ⌈Real.exp x⌉₊ ∧ x ≤ Real.log ⌈Real.exp x⌉₊ ∧
      (⌈Real.exp x⌉₊:ℝ) ≤ 2*Real.exp x := by
  have h := Real.exp_pos x
  refine ⟨Nat.ceil_pos.mpr h,?_,?_⟩
  · exact (Real.log_exp x).symm.le.trans (Real.log_le_log h (Nat.le_ceil _))
  · linarith [Nat.ceil_lt_add_one h.le,Real.one_le_exp_iff.mpr hx]

theorem price {R n μ ν η k l : ℝ} (hl : 0 ≤ l)
    (hk' : k ≤ 2*Real.exp (n*R)) (hl' : l ≤ Real.exp (n*(ν+η))) :
    2*k*l*Real.exp (-(n*(μ-η))) ≤ 4*Real.exp (-(n*(μ-ν-R-2*η))) := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left hk' (by norm_num : (0:ℝ) ≤ 2)) hl' hl (by positivity))
    (Real.exp_pos _).le).trans_eq ?_
  rw [show -(n*(μ-ν-R-2*η))=n*R+n*(ν+η)+(-(n*(μ-η))) by ring,
    Real.exp_add,Real.exp_add]
  ring

theorem reward {x y : ℝ} (h : x ≤ y) : 2*x-1 ≤ (max 0 y)^2 := by
  have hh := h.trans (le_max_right 0 y)
  nlinarith [sq_nonneg (max 0 y-1)]

theorem limit {a d g : ℝ} (ha : 0 < a) (hd : 0 < d) (hg : 0 < g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,1-ε ≤
      2*(2*(1-Real.exp (-((n:ℝ)*a))-Real.exp (-((n:ℝ)*d)))-1-
      Real.sqrt (4*Real.exp (-((n:ℝ)*g))))-1 := by
  have h0 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hm := (h0.sub (exp_decay ha)).sub (exp_decay hd)
  have h := ((((hm.const_mul 2).sub h0).sub ((exp_decay hg).const_mul 4).sqrt).const_mul 2).sub h0
  rw [show 2*(2*(1-(0:ℝ)-0)-1-Real.sqrt (4*0))-1=1 by norm_num] at h
  exact h.eventually (le_mem_nhds (sub_lt_self _ hε))

variable {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E] [Nonempty A]

set_option maxHeartbeats 1800000 in
theorem finite {K : E → Matrix A A ℂ} {U : Matrix A A ℂ}
    {θ : Matrix A A ℂ} (ht : ∑ e,(K e)ᴴ*K e=1) (hθ : θ.PosSemidef) (htr : θ.trace=1)
    (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    {p : A → ℝ} {q : E → ℝ} (hq : ∀ e,0 ≤ q e)
    (hy : recv K θ=U*diagR p*Uᴴ) (hz : env K θ=diagR q)
    {n k : ℕ} (hk : 0 < k) {μ ν R a d η : ℝ} (hk' : (k:ℝ) ≤ 2*Real.exp (n*R))
    (hrecv : 1-Real.exp (-((n:ℝ)*a)) ≤ ∑ x : Fin n → A,
      if (∏ i,p (x i)) ≤ Real.exp (-((n:ℝ)*(μ-η))) then (∏ i,p (x i)) else 0)
    (henv : (∑ x : Fin n → E, if Real.exp (-((n:ℝ)*(ν+η))) ≤ ∏ i,q (x i)
      then 0 else ∏ i,q (x i)) ≤ Real.exp (-((n:ℝ)*d))) :
    feasible (power K n) k
      (2*(2*(1-Real.exp (-((n:ℝ)*a))-Real.exp (-((n:ℝ)*d)))-1-
       Real.sqrt (4*Real.exp (-((n:ℝ)*(μ-ν-R-2*η)))))-1) := by
  classical
  let : NeZero k := ⟨hk.ne'⟩
  let b := Real.exp (-((n:ℝ)*(μ-η)))
  let P₀ : Finset (Fin n → A) := univ.filter fun x => (∏ i,p (x i)) ≤ b
  let J : Finset (Fin n → E) := univ.filter fun x => Real.exp (-((n:ℝ)*(ν+η))) ≤ ∏ i,q (x i)
  let V := tensor (S := Fin n) (A := fun _ => A) (B := fun _ => A) (fun _ => U)
  let P := project V P₀
  let X := tensor (S := Fin n) (A := fun _ => A) (B := fun _ => A) (fun _ => θ)
  have hx : X.PosSemidef := tensor_psd fun _ => hθ
  have hxt : X.trace=1 := by simp only [X,tensor_trace,htr,Finset.prod_const_one]
  have ht' : ∑ e,(power K n e)ᴴ*power K n e=1 := prodK_tp (fun _ => ht)
  have hY : recv (power K n) X=V*diagR (fun x => ∏ i,p (x i))*Vᴴ := by
    unfold power X
    rw [recv_tensor]
    exact recv_spectrum (S := Fin n) hy
  have hZ : env (power K n) X=diagR (fun x => ∏ i,q (x i)) := by
    unfold power X
    rw [env_tensor]
    exact env_spectrum (S := Fin n) hz
  obtain ⟨hv,hv'⟩ := Transport.unitary_tensor (S := Fin n) (B := fun _ => A)
    (U := fun _ => U) (fun _ => hu) (fun _ => hu')
  have hp : Pᴴ=P := (Cut.self _ _).eq
  have hpp : Pᴴ*P ≤ 1 := by
    rw [hp]
    exact le_trans (idem hv P₀).le (Cut.le_one (Cut.self _ _) (idem hv P₀))
  have hb : 0 ≤ b := (Real.exp_pos _).le
  have hout : P*recv (power K n) X*Pᴴ ≤ (b:ℂ) • (1 : Matrix (Fin n → A) (Fin n → A) ℂ) := by
    rw [hp,hY]
    exact cut_dominated hv hv' hb fun i hi => (mem_filter.mp hi).2
  have hm : (1-Real.exp (-((n:ℝ)*a))-Real.exp (-((n:ℝ)*d))) ≤
      (P*recv (power K n) X*Pᴴ).trace.re - (∑ e,if e ∈ J then 0 else (env (power K n) X e e).re) := by
    rw [hp,hY,hZ,show P=project V P₀ from rfl,kept_trace hv]
    apply sub_le_sub
    · simpa only [P₀,mem_filter,mem_univ,true_and] using hrecv
    · simpa only [J,mem_filter,mem_univ,true_and,diagR,diagonal_apply_eq,Complex.ofReal_re] using henv
  obtain ⟨C,D,hc,hd,hf⟩ := OneShot.code (Fin k) ht' hx hxt hpp hb hout hm
  refine Operational.reindex hc hd (le_trans (reward ?_) hf)
  rw [Fintype.card_fin]
  have hJ : (J.card:ℝ) ≤ Real.exp ((n:ℝ)*(ν+η)) :=
    Typical.cardinality hq (env_mass ht htr hz) _
  exact sub_le_sub_left (Real.sqrt_le_sqrt (price (Nat.cast_nonneg _) hk' hJ)) _

set_option maxHeartbeats 900000 in
theorem diagonal {K : E → Matrix A A ℂ} {θ : Matrix A A ℂ}
    (ht : ∑ e,(K e)ᴴ*K e=1) (hθ : θ.PosSemidef) (htr : θ.trace=1)
    {q : E → ℝ} (hq : ∀ e,0 ≤ q e) (hz : env K θ=diagR q)
    {R : ℝ} (hR : 0 ≤ R) (hgap : R < Stationary.coherent K θ) :
    achievable K R := by
  let μ := entropy (recv K θ)
  let ν := entropy (env K θ)
  let η := (μ-ν-R)/4
  change R < μ-ν at hgap
  have hη : 0 < η := by unfold η; linarith
  have hg : 0 < μ-ν-R-2*η := by unfold η; linarith
  have h := recv_pos K hθ
  let U := h.1.eigenvectorUnitary
  have hp : ∑ i,h.1.eigenvalues i=1 := by
    rw [← spectrum_sum,recv_trace ht,htr,Complex.one_re]
  obtain ⟨a,ha,hb⟩ := Typical.receiver h.eigenvalues_nonneg hp (entropy_eigen h.1) hη
  obtain ⟨d,hd,hc⟩ := Typical.environment hq (env_mass ht htr hz)
    (show ν= -∑ i,q i*Real.log (q i) by unfold ν;rw [hz,entropy_diagonal]) hη
  refine ⟨hR,fun ε hε => ?_⟩
  filter_upwards [limit ha hd hg hε] with n hn
  obtain ⟨hk,hkR,hk'⟩ := ceiling (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hR)
  refine ⟨_,hk,(mul_le_mul_of_nonneg_left (sub_le_self _ hε.le) (Nat.cast_nonneg _)).trans hkR,?_⟩
  have hcode := finite ht hθ htr (left_unitary U) (right_unitary U) hq (diagonalize h.1)
    hz hk hk' (hb n) (hc n)
  obtain ⟨f,g,C,D,hC,hD,hf⟩ := hcode
  exact ⟨f,g,C,D,hC,hD,hn.trans hf⟩

theorem direct {K : E → Matrix A A ℂ} {θ : Matrix A A ℂ}
    (ht : ∑ e,(K e)ᴴ*K e=1) (hθ : θ.PosSemidef) (htr : θ.trace=1)
    {R : ℝ} (hR : 0 ≤ R) (hgap : R < Stationary.coherent K θ) :
    achievable K R := by
  obtain ⟨L,q,h,hz,hq⟩ := Compression.orthogonalize K hθ
  have he : recv (Distance.rotate 1 K)=recv L := by
    have hr : Distance.rotate 1 K=K := by funext e; simp [Distance.rotate]
    rw [hr,h]
  apply (achievable_aligned (by simp) (by simp) he R).mpr
  rw [Transport.coherent_eq_recv h hθ] at hgap
  exact diagonal (Compression.tp_eq h ht) hθ htr hq hz hR hgap

theorem single_letter {K : E → Matrix A A ℂ} (ht : ∑ e,(K e)ᴴ*K e=1)
    (R : ℝ) (hR : 0 ≤ R) (hgap : R < Transport.Q₁ K) : achievable K R := by
  obtain ⟨θ,hθ,htr,hmax⟩ := Optimization.exists_maximum ht
  rw [Transport.value hθ htr hmax] at hgap
  exact direct ht hθ htr hR hgap

end UnitaryCapacity.IID

