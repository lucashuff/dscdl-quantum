module

public import UnitaryCapacity.Independent
public import UnitaryCapacity.UniformRisk
public import UnitaryCapacity.Operational
public import UnitaryCapacity.OneShot
public import UnitaryCapacity.Cut

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Finite codes with explicit dimension-only constants under an
aggregate entropy gap, without identical local spectra. -/
namespace UnitaryCapacity.UniformCode
open Operators Channel Spectral Cut Operational UniformTail
open scoped ComplexOrder Matrix.Norms.L2Operator

def estimate (d ε n : ℝ) :=
  (max 0 (1-4*Real.exp (-(n*(step d ε*ε/2)))-Real.sqrt 2*Real.exp (-(n*ε))))^2

theorem budget {μ ν a k l : ℝ} (hk : 0 < k) (hl : 0 ≤ l)
    (hk' : Real.log k ≤ μ-ν-4*a) (hl' : l ≤ Real.exp (ν+a)) :
    Real.sqrt (2*k*l*Real.exp (-(μ-a))) ≤ Real.sqrt 2*Real.exp (-a) := by
  have hk'' := (Real.log_le_iff_le_exp hk).mp hk'
  have h : 2*k*l*Real.exp (-(μ-a)) ≤ 2*Real.exp (-a)^2 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left hk'' (by norm_num : (0:ℝ) ≤ 2)) hl' hl (by positivity))
      (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc (2:ℝ),mul_assoc (2:ℝ),← Real.exp_add,← Real.exp_add,sq,
      ← Real.exp_add]
    ring_nf
  exact (Real.sqrt_le_sqrt h).trans_eq (by rw [Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (Real.exp_pos _).le])

variable {S : Type} [Fintype S] [DecidableEq S] {A E : S → Type}
    [∀ i,Fintype (A i)] [∀ i,Fintype (E i)] [∀ i,Nonempty (A i)]
    [∀ i,DecidableEq (A i)] [∀ i,DecidableEq (E i)]

set_option maxHeartbeats 2000000 in
theorem finite {d ε : ℝ} (hd : 1 ≤ d) (hε : 0 < ε)
    (hA : ∀ i,(Fintype.card (A i):ℝ) ≤ d^2) (hE : ∀ i,(Fintype.card (E i):ℝ) ≤ d^2)
    {K : ∀ i,E i → Matrix (A i) (A i) ℂ}
    {U θ : ∀ i,Matrix (A i) (A i) ℂ}
    (ht : ∀ i,∑ e,(K i e)ᴴ*K i e=1)
    (hθ : ∀ i,(θ i).PosSemidef) (htr : ∀ i,(θ i).trace=1)
    (hu : ∀ i,(U i)ᴴ*U i=1) (hu' : ∀ i,U i*(U i)ᴴ=1)
    {p : ∀ i,A i → ℝ} {q : ∀ i,E i → ℝ}
    (hp : ∀ i b,0 < p i b) (hq : ∀ i e,0 < q i e)
    (hp' : ∀ i,∑ b,p i b=1) (hq' : ∀ i,∑ e,q i e=1)
    (hy : ∀ i,recv (K i) (θ i)=U i*diagR (p i)*(U i)ᴴ)
    (hz : ∀ i,env (K i) (θ i)=diagR (q i))
    {μ ν : S → ℝ} (hμ : ∀ i,μ i= -∑ b,p i b*Real.log (p i b))
    (hν : ∀ i,ν i= -∑ e,q i e*Real.log (q i e))
    {k : ℕ} (hk : 0 < k)
    (hgap : Real.log k ≤ (∑ i,μ i)-(∑ i,ν i)-4*((Fintype.card S:ℝ)*ε)) :
    feasible (prodK K) k (estimate d ε (Fintype.card S)) := by
  classical
  let : NeZero k := ⟨hk.ne'⟩
  let n := (Fintype.card S:ℝ)
  let a := Real.exp (-(n*(step d ε*ε/2)))
  let b := Real.exp (-((∑ i,μ i)-n*ε))
  let P₀ : Finset (∀ i,A i) := univ.filter fun y => (∏ i,p i (y i)) ≤ b
  let J : Finset (∀ i,E i) := univ.filter fun y =>
    Real.exp (-((∑ i,ν i)+n*ε)) ≤ (∏ i,q i (y i))
  let V := tensor U
  let P := project V P₀
  let X := tensor θ
  have hx : X.PosSemidef := tensor_psd hθ
  have hxt : X.trace=1 := by simp only [X,tensor_trace,htr,Finset.prod_const_one]
  have ht' := prodK_tp (K := K) ht
  have hY : recv (prodK K) X=V*diagR (fun y => ∏ i,p i (y i))*Vᴴ := by
    unfold X
    rw [recv_tensor]
    exact UniformRisk.receiver hy
  have hZ : env (prodK K) X=diagR (fun y => ∏ i,q i (y i)) := by
    unfold X
    rw [env_tensor]
    simp only [hz,diagR,tensor_diag,Complex.ofReal_prod]
  obtain ⟨hv,hv'⟩ := Transport.unitary_tensor hu hu'
  have hP : Pᴴ=P := (Cut.self _ _).eq
  have hpp : Pᴴ*P ≤ 1 := by
    rw [hP]
    exact le_trans (idem hv P₀).le (Cut.le_one (Cut.self _ _) (idem hv P₀))
  have hb : 0 ≤ b := (Real.exp_pos _).le
  have hout : P*recv (prodK K) X*Pᴴ ≤ (b:ℂ) • (1 : Matrix (∀ i,A i) (∀ i,A i) ℂ) := by
    rw [hP,hY]
    exact cut_dominated hv hv' hb fun i hi => (mem_filter.mp hi).2
  have hm : 1-a-a ≤ (P*recv (prodK K) X*Pᴴ).trace.re -
      (∑ e,if e ∈ J then 0 else (env (prodK K) X e e).re) := by
    rw [hP,hY,hZ,show P=project V P₀ from rfl,kept_trace hv]
    apply sub_le_sub
    · simpa only [P₀,mem_filter,mem_univ,true_and] using
        Independent.receiver hp hp' hμ hd hA hε
    · simpa only [J,mem_filter,mem_univ,true_and,diagR,diagonal_apply_eq,Complex.ofReal_re] using
        Independent.environment hq hq' hν hd hE hε
  obtain ⟨C,D,hc,hD,hf⟩ := OneShot.code (Fin k) ht' hx hxt hpp hb hout hm
  refine Operational.reindex hc hD (le_trans ?_ hf)
  rw [Fintype.card_fin]
  have hJ : (J.card:ℝ) ≤ Real.exp ((∑ i,ν i)+n*ε) := Independent.selected hq hq' _
  have hprice := budget (Nat.cast_pos.mpr hk) (Nat.cast_nonneg _) hgap hJ
  apply pow_le_pow_left₀ (by positivity)
  apply max_le_max le_rfl
  change 1-4*a-_ ≤ 2*(1-a-a)-1-Real.sqrt (2*(k:ℝ)*J.card*b)
  unfold b
  unfold n at *
  linarith

end UnitaryCapacity.UniformCode
