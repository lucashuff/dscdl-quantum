module

public import UnitaryCapacity.Mass

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Filtering the receiver and selecting a subset of environmental indices.
The two marginal failure probabilities can be added without any
independence assumption. -/
namespace UnitaryCapacity.Postselect
open Operators Spectral Channel Arrays Blocks Polar Mass
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq E]

omit [DecidableEq A] [DecidableEq B] in
theorem subset {I J : Type} [Fintype I] [Fintype J] {i : J → I}
    (hi : Function.Injective i) (V : I → Matrix A B ℂ) :
    (∑ j,(V (i j))ᴴ*V (i j)) ≤ ∑ e,(V e)ᴴ*V e := by
  classical
  rw [← Finset.sum_image (f := fun e => (V e)ᴴ*V e) (s := univ) hi.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
    (Matrix.posSemidef_conjTranspose_mul_self _).nonneg

omit [DecidableEq E] in
theorem contract_selected {K : E → Matrix B A ℂ} (ht : ∑ e,(K e)ᴴ*K e=1)
    {P : Matrix B B ℂ} (hp : Pᴴ*P ≤ 1) {J : Type} [Fintype J]
    {i : J → E} (hi : Function.Injective i) :
    ∑ e,(P*K (i e))ᴴ*(P*K (i e)) ≤ 1 := by
  refine le_trans (Finset.sum_le_sum fun e _ => ?_) ((subset hi K).trans_eq ht)
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (K (i e))ᴴ]
  exact contract hp _

omit [DecidableEq A] [DecidableEq B] [DecidableEq E] in
theorem output_id (K : E → Matrix B A ℂ) (P : Matrix B B ℂ)
    (F : Matrix A A ℂ) :
    output (fun e => P*K e*F)=P*recv K (F*Fᴴ)*Pᴴ := by
  simp only [output,recv,Matrix.mul_sum,Matrix.sum_mul,conjTranspose_mul,Matrix.mul_assoc]

omit [DecidableEq A] [DecidableEq E] in
theorem output_le {K : E → Matrix B A ℂ} {P : Matrix B B ℂ}
    {F : Matrix A A ℂ} {b : ℝ} (hb : P*recv K (F*Fᴴ)*Pᴴ ≤ (b:ℂ) • (1 : Matrix B B ℂ))
    {J : Type} [Fintype J] {i : J → E} (hi : Function.Injective i) :
    output (fun e => P*K (i e)*F) ≤ (b:ℂ) • (1 : Matrix B B ℂ) := by
  rw [← output_id] at hb
  apply le_trans _ hb
  simpa only [output,conjTranspose_conjTranspose] using subset hi (fun e => (P*K e*F)ᴴ)

omit [Fintype E] [DecidableEq A] [DecidableEq E] in
theorem marginal (K : E → Matrix B A ℂ) (F : Matrix A A ℂ) (e : E) :
    (env K (F*Fᴴ) e e).re=hsSq (K e*F) := by
  rw [env,joint,Matrix.of_apply,Matrix.one_mul,hsSq,Matrix.trace_mul_comm (K e*F)ᴴ,
    conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq A] in
theorem loss (K : E → Matrix B A ℂ) {P : Matrix B B ℂ} (hp : Pᴴ*P ≤ 1)
    (F : Matrix A A ℂ) (J : Finset E) :
    (P*recv K (F*Fᴴ)*Pᴴ).trace.re -
        (∑ e,if e ∈ J then 0 else (env K (F*Fᴴ) e e).re) ≤
      (gram (fun e : J => P*K e.val*F)).trace.re := by
  let f := fun e => hsSq (P*K e*F)
  have h1 : (∑ e : J,f e.val) = ∑ e,if e ∈ J then f e else 0 := by
    rw [Finset.sum_coe_sort,← Finset.sum_filter]
    simp
  rw [← output_id,output_trace,gram_trace,gram_trace]
  change (∑ e,f e) - _ ≤ ∑ e : J,f e.val
  rw [h1,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases h : e ∈ J
  · simp [h]
  simp only [ite_eq_right h,marginal,sub_nonpos]
  have he : Pᴴ*P ≤ (↑(1:ℝ):ℂ) • (1 : Matrix B B ℂ) := by simpa using hp
  simpa only [f,Matrix.mul_assoc,one_mul] using Estimates.contraction he (K e*F)

theorem decoder_project {M J : Type} [Fintype M] [Fintype J]
    {P : Matrix B B ℂ} (hp : Pᴴ*P ≤ 1)
    {D : J → Matrix M B ℂ} (hd : ∑ j,(D j)ᴴ*D j ≤ 1) :
    ∑ j,(D j*P)ᴴ*(D j*P) ≤ 1 := by
  calc
    _=Pᴴ*(∑ j,(D j)ᴴ*D j)*P := by
      rw [Matrix.mul_sum,Matrix.sum_mul]
      simp only [conjTranspose_mul,Matrix.mul_assoc]
    _ ≤ _ := (contract hd P).trans hp

end UnitaryCapacity.Postselect

