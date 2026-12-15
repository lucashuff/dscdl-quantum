module

public import UnitaryCapacity.Decoder
public import UnitaryCapacity.Cut

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Binning and cancellation of the test chosen for an individual
joint input. Each encoder branch may use a different test. -/
namespace UnitaryCapacity.Bins
open Operators Spectral Channel Coding Estimates Decoder Cut
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B M E G J : Type*}
  [Fintype A] [Fintype B] [Fintype M] [Fintype E] [Fintype G] [Fintype J]

theorem split_sq (x y : ℂ) :
    Complex.normSq (x+y) ≤ 2*(Complex.normSq x+Complex.normSq y) := by
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im]
  nlinarith [sq_nonneg (x.re-y.re),sq_nonneg (x.im-y.im)]

theorem split_output [DecidableEq B] {D : G → Matrix M B ℂ}
    (htp : ∑ j, (D j)ᴴ*D j=1) (X Y : Matrix B M ℂ) :
    (∑ j,Complex.normSq (D j*X).trace) ≤
      2*((∑ j,Complex.normSq (D j*Y).trace)+(Fintype.card M:ℝ)*hsSq (X-Y)) := by
  rw [← kraus_total htp (X-Y),Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have he : (D j*X).trace = (D j*Y).trace + (D j*(X-Y)).trace := by
    rw [← trace_add,← Matrix.mul_add,add_sub_cancel]
  rw [he]
  exact (split_sq _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (trace_sq _)) (by norm_num))

theorem fiber_sum [DecidableEq J] (l : E → J) (w : E → ℝ) :
    (∑ e,w e)=∑ j,∑ e : {e // l e=j},w e.val := by
  rw [← Fintype.sum_sigma (fun a : Σ j,{e // l e=j} => w a.2.val)]
  let f : (Σ j,{e // l e=j}) ≃ E :=
    { toFun := fun a => a.2.val
      invFun := fun e => ⟨l e,e,rfl⟩
      left_inv := by rintro ⟨_,e,rfl⟩; rfl
      right_inv := fun _ => rfl }
  exact (f.sum_comp w).symm

variable [DecidableEq B] [DecidableEq E] [DecidableEq J]

theorem kept {K : E → Matrix B A ℂ} {D : G → Matrix M B ℂ}
    (hd : ∑ j,(D j)ᴴ*D j=1) {U : Matrix B B ℂ} (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    {p : B → ℝ} {r : E → ℝ} (hr : ∀ e,0 < r e)
    {T : Matrix A M ℂ} {W : Matrix B B ℂ} (hw : W.PosDef)
    (hf : hsSq (weighted K r (T*Tᴴ) W) ≤ 1)
    (hcost : let L := U*diagR (fun i => Real.sqrt (p i))*Uᴴ
             (L*W⁻¹*L*W⁻¹).trace.re ≤ 1)
    {l : E → J} {b c : J → ℝ} (hb : ∀ j,0 ≤ b j) (hc : ∀ j,0 < c j)
    (he : ∀ e,r e^4 ≤ b (l e)) {T₀ : J → Finset B}
    (ht : ∀ j i,i ∈ T₀ j → c j ≤ p i)
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ j,b j ≤ a^2*(Fintype.card M:ℝ)*c j) :
    (∑ e, ∑ j, Complex.normSq (D j*(project U (T₀ (l e))*K e*T)).trace) ≤
      (Fintype.card J:ℝ)*(a*(Fintype.card M:ℝ)) := by
  rw [fiber_sum l,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum fun j _ => ?_
  have hov := select_cost hu hu' hw.inv.1 (hc j) (ht j) hcost
  classical
  have h1 := undo (T := T) hr hw (Cut.self U (T₀ j)) hf
    (Subtype.val_injective (p := fun e => l e=j)) (fun e => (he e.val).trans_eq
      (congrArg b e.property)) (hb j) hd
  have h2 (e : {e // l e=j}) : T₀ (l e.val)=T₀ j := congrArg T₀ e.property
  simp_rw [h2]
  apply le_of_sq_le_sq _ (by positivity)
  have hm := Nat.cast_nonneg (α := ℝ) (Fintype.card M)
  refine h1.trans (le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hov hm) (hb j)) ?_)
  refine le_trans (mul_le_mul_of_nonneg_right (h j) (mul_nonneg hm (inv_pos.mpr (hc j)).le)) ?_
  have hn := hc j
  field_simp
  exact le_of_eq (by ring)

theorem pure {K : E → Matrix B A ℂ} {D : G → Matrix M B ℂ}
    (hd : ∑ j,(D j)ᴴ*D j=1) {U : Matrix B B ℂ} (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    {p : B → ℝ} {r : E → ℝ} (hr : ∀ e,0 < r e)
    {T : Matrix A M ℂ} {W : Matrix B B ℂ} (hw : W.PosDef)
    (hf : hsSq (weighted K r (T*Tᴴ) W) ≤ 1)
    (hcost : let L := U*diagR (fun i => Real.sqrt (p i))*Uᴴ
             (L*W⁻¹*L*W⁻¹).trace.re ≤ 1)
    {l : E → J} {b c : J → ℝ} (hb : ∀ j,0 ≤ b j) (hc : ∀ j,0 < c j)
    (he : ∀ e,r e^4 ≤ b (l e)) {T₀ : J → Finset B}
    (ht : ∀ j i,i ∈ T₀ j → c j ≤ p i)
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ j,b j ≤ a^2*(Fintype.card M:ℝ)*c j)
    {q : ℝ} (hbad : (∑ e, ∑ i, if i ∈ T₀ (l e) then 0 else
      ((Uᴴ*(K e*(T*Tᴴ)*(K e)ᴴ)*U) i i).re) ≤ q) :
    (∑ e,∑ j, Complex.normSq (D j*K e*T).trace) ≤
      (Fintype.card M:ℝ)*(2*((Fintype.card J:ℝ)*a+q)) := by
  let P := fun e => project U (T₀ (l e))
  have hgood := kept hd hu hu' hr hw hf hcost hb hc he ht ha h
  have ho : ∑ e,hsSq (K e*T-P e*(K e*T)) ≤ q := by
    have heq (e) : (K e*T)*(K e*T)ᴴ=K e*(T*Tᴴ)*(K e)ᴴ := by
      simp only [conjTranspose_mul,Matrix.mul_assoc]
    simp only [P,omit_energy hu hu',heq]
    exact hbad
  have hle := Finset.sum_le_sum (s := univ) fun e _ => split_output hd (K e*T) (P e*(K e*T))
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum] at hle
  have hgap := mul_le_mul_of_nonneg_left ho (Nat.cast_nonneg (α := ℝ) (Fintype.card M))
  simp only [P,Matrix.mul_assoc] at hle hgap hgood ⊢
  linarith

theorem hs_trace (T : Matrix A M ℂ) :
    (hsSq T:ℂ)=(T*Tᴴ).trace := by
  rw [hsSq,Matrix.trace_mul_comm Tᴴ]
  exact Complex.conj_eq_iff_re.mp (by
    rw [← Complex.star_def,← Matrix.trace_conjTranspose,conjTranspose_mul,
      conjTranspose_conjTranspose])

omit [DecidableEq B] [DecidableEq E] in
theorem scaled {K : E → Matrix B A ℂ} {D : G → Matrix M B ℂ}
    {b : ℝ} (hu : ∀ T : Matrix A M ℂ, (T*Tᴴ).trace=1 →
      (∑ e,∑ j, Complex.normSq (D j*K e*T).trace) ≤ b) (C : Matrix A M ℂ) :
    (∑ e,∑ j, Complex.normSq (D j*K e*C).trace) ≤ hsSq C*b := by
  rcases (hsSq_nonneg C).eq_or_lt with h|h
  · have hz : (C*Cᴴ).trace=0 := by rw [← hs_trace,← h,Complex.ofReal_zero]
    rw [Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hz]
    simp [hsSq]
  let r := Real.sqrt (hsSq C)
  have hr : 0 < r := Real.sqrt_pos.mpr h
  have h1 : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let T := (r:ℂ)⁻¹ • C
  have hh : r^2=hsSq C := Real.sq_sqrt h.le
  have ht : (T*Tᴴ).trace=1 := by
    rw [show T=(r:ℂ)⁻¹ • C from rfl,conjTranspose_smul,star_inv₀,Complex.star_def,
      Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,
      smul_eq_mul,smul_eq_mul,← hs_trace,← hh,Complex.ofReal_pow]
    field_simp
  have he : C=(r:ℂ) • T := (smul_inv_smul₀ h1 C).symm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu T ht) h.le)
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun j _ => ?_
  conv_lhs => rw [he]
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.normSq_mul,Complex.normSq_ofReal,
    ← sq,hh]

omit [DecidableEq B] [DecidableEq E] in
theorem code [Nonempty M] [DecidableEq M] {K : E → Matrix B A ℂ} {D : G → Matrix M B ℂ}
    {I : Type*} [Fintype I] {C : I → Matrix A M ℂ} (hc : ∑ i,(C i)ᴴ*C i=1)
    {q : ℝ} (hp : ∀ T : Matrix A M ℂ, (T*Tᴴ).trace=1 →
      (∑ e,∑ j, Complex.normSq (D j*K e*T).trace) ≤ (Fintype.card M:ℝ)*q) :
    fidelity K C D ≤ q := by
  rw [fidelity,div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum fun i _ => scaled hp (C i)).trans ?_
  rw [← Finset.sum_mul,tp_mass hc]
  exact le_of_eq (by ring)

end UnitaryCapacity.Bins

