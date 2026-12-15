module

public import UnitaryCapacity.Estimates
public import UnitaryCapacity.Distance

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Unassisted entanglement transmission. An encoder and decoder are
arbitrary finite Kraus families, required explicitly to be trace preserving.
All rates are in nats per channel use. -/
namespace UnitaryCapacity.Coding
open Operators Channel Spectral Distance Exchange
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B M E F G : Type*} [Fintype A] [Fintype B] [Fintype M]
  [Fintype E] [Fintype F] [Fintype G]

/-- Squared overlap with the maximally entangled state, in Kraus coordinates. -/
def fidelity (K : E → Matrix B A ℂ) (C : F → Matrix A M ℂ)
    (D : G → Matrix M B ℂ) : ℝ :=
  (∑ i, ∑ e, ∑ j, Complex.normSq (D j * K e * C i).trace) /
    (Fintype.card M:ℝ)^2

theorem fidelity_nonneg (K : E → Matrix B A ℂ) (C : F → Matrix A M ℂ)
    (D : G → Matrix M B ℂ) : 0 ≤ fidelity K C D :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (sq_nonneg _)

theorem kraus_total {K : E → Matrix B A ℂ} [DecidableEq A]
    (htp : ∑ e, (K e)ᴴ*K e=1) (X : Matrix A M ℂ) :
    (∑ e, hsSq (K e*X)) = hsSq X := by
  simp only [hsSq,conjTranspose_mul,← Complex.re_sum,← trace_sum]
  congr 2
  calc
    _ = Xᴴ*(∑ e, (K e)ᴴ*K e)*X := by
      rw [Matrix.mul_sum,Matrix.sum_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [htp,Matrix.mul_one]

theorem trace_sq (X : Matrix M M ℂ) :
    Complex.normSq X.trace ≤ (Fintype.card M:ℝ)*hsSq X := by
  have h := Estimates.cauchy (fun _ : M => (1:ℂ)) (fun i => X i i)
  simp only [one_mul,Complex.normSq_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_one] at h
  refine le_trans h (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [hsSq_entries]
  exact Finset.sum_le_sum fun i _ => Finset.single_le_sum
    (f := fun j => Complex.normSq (X i j)) (fun j _ => Complex.normSq_nonneg _) (mem_univ i)

theorem tp_mass [DecidableEq M] {C : F → Matrix A M ℂ} (htp : ∑ i, (C i)ᴴ*C i=1) :
    (∑ i,hsSq (C i))=(Fintype.card M:ℝ) := by
  simp only [hsSq,← Complex.re_sum,← trace_sum,htp,Matrix.trace_one,Complex.natCast_re]

theorem fidelity_le_one [DecidableEq A] [DecidableEq B] [DecidableEq M] [Nonempty M]
    {K : E → Matrix B A ℂ} {C : F → Matrix A M ℂ} {D : G → Matrix M B ℂ}
    (ht : ∑ e, (K e)ᴴ*K e=1) (hc : ∑ i,(C i)ᴴ*C i=1) (hd : ∑ j,(D j)ᴴ*D j=1) :
    fidelity K C D ≤ 1 := by
  rw [fidelity,div_le_one (by positivity)]
  have h (i : F) (e : E) :
      (∑ j,Complex.normSq (D j*K e*C i).trace) ≤ (Fintype.card M:ℝ)*hsSq (K e*C i) := by
    rw [← kraus_total hd (K e*C i),Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by rw [Matrix.mul_assoc]; exact trace_sq _
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun e _ => h i e).trans ?_
  simp_rw [← Finset.mul_sum,kraus_total ht,tp_mass hc,sq]
  exact le_rfl

variable [DecidableEq A] [DecidableEq B] [DecidableEq M]

def composite (K : E → Matrix B A ℂ) (C : F → Matrix A M ℂ)
    (D : G → Matrix M B ℂ) (i : F × E × G) :=
  D i.2.2 * K i.2.1 * C i.1

theorem composite_tp {K : E → Matrix B A ℂ} {C : F → Matrix A M ℂ} {D : G → Matrix M B ℂ}
    (ht : ∑ e, (K e)ᴴ*K e=1) (hc : ∑ i,(C i)ᴴ*C i=1) (hd : ∑ j,(D j)ᴴ*D j=1) :
    ∑ i, (composite K C D i)ᴴ * composite K C D i=1 := by
  have h (i e) : (∑ j, (D j*K e*C i)ᴴ*(D j*K e*C i))=(K e*C i)ᴴ*(K e*C i) := by
    rw [show (K e*C i)ᴴ*(K e*C i)=(K e*C i)ᴴ*(∑ j,(D j)ᴴ*D j)*(K e*C i) by
      rw [hd,Matrix.mul_one],Matrix.mul_sum,Matrix.sum_mul]
    simp only [conjTranspose_mul,Matrix.mul_assoc]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,composite,h]
  calc
    _ = ∑ i, (C i)ᴴ*(∑ e, (K e)ᴴ*K e)*C i := by
      simp only [conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
    _ = _ := by simp only [ht,Matrix.mul_one,hc]

theorem column_entry (T X : Matrix M M ℂ) :
    (column T)ᴴ*(X ⊗ₖ (1 : Matrix M M ℂ))*column T =
      ((Tᴴ*X*T).trace) • (1 : Matrix Unit Unit ℂ) := by
  rw [Matrix.mul_assoc,column_mul,Matrix.mul_assoc]
  ext i j
  cases i
  cases j
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,column,Fintype.sum_prod_type_right]

def vector (M : Type*) [Fintype M] [DecidableEq M] : Matrix M M ℂ :=
  ((Real.sqrt (Fintype.card M:ℝ):ℂ))⁻¹ • 1

theorem vector_id [Nonempty M] (X : Matrix M M ℂ) :
    ((vector M)ᴴ*X*vector M).trace=X.trace/(Fintype.card M:ℂ) := by
  have hs : (Real.sqrt (Fintype.card M:ℝ):ℂ)^2=Fintype.card M := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  simp only [vector,conjTranspose_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal,
    conjTranspose_one,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,
    trace_smul,smul_eq_mul,← mul_assoc,← sq,inv_pow,hs,div_eq_mul_inv]
  exact mul_comm _ _

def bell (M : Type*) [Fintype M] [DecidableEq M] := column (vector M) * (column (vector M))ᴴ

theorem bell_state [Nonempty M] :
    (bell M).PosSemidef ∧ (bell M).trace=1 ∧ bell M*bell M=bell M := by
  have h := vector_id (1 : Matrix M M ℂ)
  rw [Matrix.mul_one,Matrix.trace_mul_comm,Matrix.trace_one,
    div_self (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card M:ℂ) ≠ 0)] at h
  exact ⟨Matrix.posSemidef_self_mul_conjTranspose _,(column_trace _).trans h,column_proj _ h⟩

theorem overlap [Nonempty M] (X : Matrix M M ℂ) :
    (bell M*((X ⊗ₖ (1 : Matrix M M ℂ))*bell M*(X ⊗ₖ (1 : Matrix M M ℂ))ᴴ)).trace.re =
      Complex.normSq X.trace/(Fintype.card M:ℝ)^2 := by
  let V := column (vector M)
  let P := X ⊗ₖ (1 : Matrix M M ℂ)
  have h : Vᴴ*P*V=(X.trace/(Fintype.card M:ℂ)) • (1 : Matrix Unit Unit ℂ) :=
    (column_entry _ _).trans (by rw [vector_id])
  have he : (V*Vᴴ*(P*(V*Vᴴ)*Pᴴ)).trace = ((Vᴴ*P*V)*(Vᴴ*P*V)ᴴ).trace := by
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm V]
    simp only [Matrix.mul_assoc]
  change (V*Vᴴ*(P*(V*Vᴴ)*Pᴴ)).trace.re=_
  rw [he,h,Matrix.smul_mul,Matrix.one_mul,conjTranspose_smul,conjTranspose_one]
  simp [Complex.normSq_apply,Complex.mul_re,Complex.div_re,Complex.div_im]
  field_simp
  ring
 
omit [DecidableEq A] [DecidableEq B] in
theorem fidelity_overlap [Nonempty M] (K : E → Matrix B A ℂ)
    (C : F → Matrix A M ℂ) (D : G → Matrix M B ℂ) :
    (bell M*recv (amp (composite K C D) M) (bell M)).trace.re=fidelity K C D := by
  simp only [recv,amp,Matrix.mul_sum,trace_sum,Complex.re_sum,overlap,
    Fintype.sum_prod_type,composite,fidelity,Finset.sum_div]

omit [DecidableEq A] [DecidableEq B] [DecidableEq M] in
theorem composite_recv (K : E → Matrix B A ℂ) (C : F → Matrix A M ℂ)
    (D : G → Matrix M B ℂ) (X : Matrix M M ℂ) :
    recv (composite K C D) X = recv D (recv K (recv C X)) := by
  simp only [recv,composite,Fintype.sum_prod_type,conjTranspose_mul,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
  rw [Finset.sum_comm,Finset.sum_comm (s := (univ : Finset G))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]

omit [DecidableEq A] [DecidableEq B] in
theorem fidelity_congr [Nonempty M] {E' : Type*} [Fintype E'] {K : E → Matrix B A ℂ}
    {L : E' → Matrix B A ℂ} (he : recv K=recv L)
    (C : F → Matrix A M ℂ) (D : G → Matrix M B ℂ) :
    fidelity K C D=fidelity L C D := by
  have h : recv (composite K C D)=recv (composite L C D) := by
    funext X
    rw [composite_recv,composite_recv,he]
  rw [← fidelity_overlap,← fidelity_overlap,amplified_eq h]

omit [DecidableEq M] in
theorem decode_rotation {U : Matrix B B ℂ} (hu : Uᴴ*U=1)
    {D : G → Matrix M B ℂ} (hd : ∑ j,(D j)ᴴ*D j=1) :
    ∑ j,(D j*U)ᴴ*(D j*U)=1 := by
  calc
    _ = Uᴴ*(∑ j,(D j)ᴴ*D j)*U := by
      rw [Matrix.mul_sum,Matrix.sum_mul]
      simp only [conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [hd,Matrix.mul_one,hu]

omit [DecidableEq A] [DecidableEq M] in
theorem rotate_fidelity {U : Matrix B B ℂ} (hu' : U*Uᴴ=1)
    (K : E → Matrix B A ℂ) (C : F → Matrix A M ℂ) (D : G → Matrix M B ℂ) :
    fidelity K C D=fidelity (rotate U K) C (fun j => D j*U) := by
  have h (e j) : D j * U * (Uᴴ*K e) = D j*K e := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc U,hu',Matrix.one_mul]
  simp only [fidelity,rotate,h]

end UnitaryCapacity.Coding

