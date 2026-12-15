module

public import UnitaryCapacity.CenteredMoment

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! The joint tilt bound on a product with different local spectra. -/
namespace UnitaryCapacity.UniformRisk
open Operators Channel Spectral Stationary Effects Moments UniformTail
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {S : Type} [Fintype S] [DecidableEq S] {A B E : S → Type}
    [∀ i,Fintype (A i)] [∀ i,Fintype (B i)] [∀ i,Fintype (E i)]
    [∀ i,DecidableEq (A i)] [∀ i,DecidableEq (B i)]

set_option maxHeartbeats 900000 in
theorem exceptional {K : ∀ i,E i → Matrix (B i) (A i) ℂ}
    {U : ∀ i,Matrix (B i) (B i) ℂ}
    {t : ∀ i,E i → B i → ℝ} {s ε : ℝ} (hs : 0 < s)
    (hc : ∀ i,effect (K i) (U i) (fun e b => Real.exp (s*(t i e b-ε/2))) ≤ 1)
    {X : Matrix (∀ i,A i) (∀ i,A i) ℂ} (hx : X.PosSemidef) (hn : X.trace=1)
    (T : (∀ i,E i) → Finset (∀ i,B i))
    (hbad : ∀ e b,b ∉ T e → (Fintype.card S:ℝ)*ε ≤ ∑ j,t j (e j) (b j)) :
    (∑ e, ∑ b, if b ∈ T e then 0 else (entry (prodK K) (tensor U) X e b).re) ≤
      Real.exp (-((Fintype.card S:ℝ)*(s*ε/2))) := by
  classical
  let w (x : (∀ i,E i) × (∀ i,B i)) := (entry (prodK K) (tensor U) X x.1 x.2).re
  let u (x : (∀ i,E i) × (∀ i,B i)) := ∑ j,s*(t j (x.1 j) (x.2 j)-ε/2)
  have hw (x) : 0 ≤ w x := observed_nonneg _ _ hx _ _
  have hh : (∑ x,w x*Real.exp (u x)) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    simp only [u,Real.exp_sum]
    exact tested (fun _ _ _ => (Real.exp_pos _).le) hc hx hn
  have hb (x) (h : x.2 ∉ T x.1) : (Fintype.card S:ℝ)*(s*ε/2) ≤ u x := by
    unfold u
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,card_univ,nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hbad _ _ h) hs.le]
  have hr := rare w u hw (fun x => x.2 ∉ T x.1) hb hh
  rw [Fintype.sum_prod_type] at hr
  simpa only [w,ite_not] using hr

theorem receiver {U : ∀ i,Matrix (B i) (B i) ℂ} {X : ∀ i,Matrix (B i) (B i) ℂ}
    {p : ∀ i,B i → ℝ} (hy : ∀ i,X i=U i*diagR (p i)*(U i)ᴴ) :
    tensor X=tensor U*diagR (fun x => ∏ i,p i (x i))*(tensor U)ᴴ := by
  have he : diagR (fun x : ∀ i,B i => ∏ i,p i (x i)) =
      tensor (fun i => diagR (p i)) := by
    simp only [diagR,tensor_diag,Complex.ofReal_prod]
  simp only [he,tensor_conj,tensor_mul,funext hy]

end UnitaryCapacity.UniformRisk
