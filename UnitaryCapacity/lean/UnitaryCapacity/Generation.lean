module

public import UnitaryCapacity.Operational
public import UnitaryCapacity.Bins

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A finite relation between arbitrary entanglement generation and
transmission. If all codes for a fixed channel and decoder have fidelity
at most q², then every prepared state gives Bell overlap at most q.
The encoder uses the adjoint of a single coherent Kraus combination. -/
namespace UnitaryCapacity.Generation
open Operators Channel Spectral Estimates Exchange Coding Completion
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B M E G : Type} [Fintype A] [Fintype B] [Fintype M]
    [Fintype E] [Fintype G] [DecidableEq A] [DecidableEq B] [DecidableEq M]

theorem normalized {z : E → ℂ} (hz : 0 < ∑ e,Complex.normSq (z e)) :
    ∃ x : E → ℂ, (∑ e,Complex.normSq (x e))=1 ∧
      Complex.normSq (∑ e,x e*z e)=∑ e,Complex.normSq (z e) := by
  let r := Real.sqrt (∑ e,Complex.normSq (z e))
  have hr : 0 < r := Real.sqrt_pos.mpr hz
  have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hs : r^2=∑ e,Complex.normSq (z e) := Real.sq_sqrt hz.le
  refine ⟨fun e => star (z e)/(r:ℂ),?_,?_⟩
  · simp only [Complex.normSq_div,Complex.star_def,Complex.normSq_conj,
      Complex.normSq_ofReal,← sq,← Finset.sum_div,hs,div_self hz.ne']
  · have h (e) : star (z e)/(r:ℂ)*z e=(Complex.normSq (z e):ℂ)/(r:ℂ) := by
      rw [div_mul_eq_mul_div,Complex.star_def,mul_comm,Complex.mul_conj]
    rw [Finset.sum_congr rfl (fun e _ => h e),← Finset.sum_div,← Complex.ofReal_sum,
      ← hs,Complex.ofReal_pow,sq,mul_div_cancel_right₀ _ hr',Complex.normSq_ofReal,sq]

omit [DecidableEq M] in
theorem combine {F : E → Matrix M A ℂ} (ht : ∑ i,(F i)ᴴ*F i=1)
    {x : E → ℂ} (hx : ∑ e,Complex.normSq (x e)=1) :
    let W := ∑ i,x i • F i
    Wᴴ*W ≤ 1 := by
  intro W
  have h1 : (∑ i,(star (x i) * x i))=1 := by
    simp_rw [show ∀ i,star (x i)*x i=(Complex.normSq (x i):ℂ) from fun i => by
      rw [Complex.star_def,mul_comm,Complex.mul_conj]]
    rw [← Complex.ofReal_sum,hx,Complex.ofReal_one]
  have hp := Matrix.posSemidef_sum univ fun i _ =>
    Matrix.posSemidef_conjTranspose_mul_self (F i-star (x i) • W)
  have h2 : ∑ i,(F i)ᴴ*(star (x i) • W)=Wᴴ*W := by
    rw [show Wᴴ=(∑ i,star (x i) • (F i)ᴴ) by
      simp only [W,conjTranspose_sum,conjTranspose_smul],Matrix.sum_mul]
    simp only [Matrix.smul_mul,Matrix.mul_smul]
  have h3 : ∑ i,(star (x i) • W)ᴴ*F i=Wᴴ*W := by
    conv_rhs => arg 2; rw [show W=∑ i,x i • F i from rfl]
    simp only [Matrix.mul_sum,Matrix.mul_smul,conjTranspose_smul,star_star,Matrix.smul_mul]
  have h4 : ∑ i,(star (x i) • W)ᴴ*(star (x i) • W)=Wᴴ*W := by
    simp only [conjTranspose_smul,star_star,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      ← Finset.sum_smul,h1,one_smul]
  simp only [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Finset.sum_sub_distrib,
    h2,h3,h4,ht,sub_self,sub_zero] at hp
  exact sub_nonneg.mp hp.nonneg

theorem pick {F : E → Matrix M A ℂ} (ht : ∑ i,(F i)ᴴ*F i=1)
    {T : Matrix A M ℂ} (hT : (T*Tᴴ).trace=1) :
    ∃ C : Matrix A M ℂ,Cᴴ*C ≤ 1 ∧
      (∑ e, Complex.normSq (F e*T).trace)^2 ≤ ∑ e, Complex.normSq (F e*C).trace := by
  let z (e) := (F e*T).trace
  change ∃ C : Matrix A M ℂ, Cᴴ*C ≤ 1 ∧ (∑ e,Complex.normSq (z e))^2 ≤ _
  rcases (Finset.sum_nonneg (s := univ) fun e _ => Complex.normSq_nonneg (z e)).eq_or_lt with h|h
  · exact ⟨0,by simp,by simp [← h]⟩
  obtain ⟨x,hx,he⟩ := normalized h
  let W := ∑ i,x i • F i
  have hW : Wᴴ*W ≤ 1 := combine ht hx
  refine ⟨Wᴴ,Polar.flip (by rwa [conjTranspose_conjTranspose]),?_⟩
  have h1 : (∑ e,Complex.normSq (z e)) ≤ hsSq W := by
    have h' := inner_cauchy Wᴴ T
    have ht' : hsSq T=1 := by rw [hsSq,Matrix.trace_mul_comm,hT,Complex.one_re]
    rw [adjoint_sq,conjTranspose_conjTranspose,ht',mul_one] at h'
    rwa [← he,show (∑ e,x e*z e)=(W*T).trace by
      simp only [W,z,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul]]
  have h2 := cauchy x (fun e => (F e*Wᴴ).trace)
  rw [hx,one_mul] at h2
  have h3 : ∑ e,x e*(F e*Wᴴ).trace=(hsSq W:ℂ) := by
    rw [Bins.hs_trace]
    simp only [show W=∑ i,x i • F i from rfl,Matrix.sum_mul,Matrix.smul_mul,
      trace_sum,trace_smul,smul_eq_mul]
  rw [h3,Complex.normSq_ofReal,← sq] at h2
  exact (pow_le_pow_left₀ h.le h1 2).trans h2

theorem pure [Nonempty A] [Nonempty M] {K : E → Matrix B A ℂ} {D : G → Matrix M B ℂ}
    (ht : ∑ e,(K e)ᴴ*K e=1) (hd : ∑ j,(D j)ᴴ*D j=1)
    {q : ℝ} (hq : 0 ≤ q)
    (hu : ∀ C : Unit ⊕ M → Matrix A M ℂ,(∑ i,(C i)ᴴ*C i=1) → fidelity K C D ≤ q^2)
    (T : Matrix A M ℂ) (hT : (T*Tᴴ).trace=1) :
    (∑ e, ∑ j,Complex.normSq (D j*K e*T).trace) ≤ (Fintype.card M:ℝ)*q := by
  let F (u : E × G) := D u.2 * K u.1
  have hf : ∑ u,(F u)ᴴ*F u=1 := by
    have h (e) : ∑ j,(D j*K e)ᴴ*(D j*K e)=(K e)ᴴ*K e := by
      calc
        _ = (K e)ᴴ*(∑ j,(D j)ᴴ*D j)*K e := by
          simp only [conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
        _ = _ := by rw [hd,Matrix.mul_one]
    rw [Fintype.sum_prod_type]
    simp only [F,h,ht]
  obtain ⟨C,hC,h⟩ := pick hf hT
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  obtain ⟨L,hl,htl⟩ := fill (C := fun _ : Unit => C) (by simpa using hC)
  have hv := (retain K L D (.inl ()) (Function.injective_id (α := E))
    (Function.injective_id (α := G))).trans (hu L htl)
  rw [hl,div_le_iff₀ (by positivity)] at hv
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_comm _ (q^2)]
  exact h.trans hv

theorem col_overlap [Nonempty M] (X : Matrix M M ℂ) :
    (bell M*(column X*(column X)ᴴ)).trace.re=Complex.normSq X.trace/(Fintype.card M:ℝ) := by
  let r := Real.sqrt (Fintype.card M:ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let Y := (r:ℂ) • X
  have hy : Y*vector M=X := by
    change ((r:ℂ) • X)*((r:ℂ)⁻¹ • (1 : Matrix M M ℂ))=_
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,smul_inv_smul₀ hr']
  have he : column X*(column X)ᴴ =
      (Y ⊗ₖ (1 : Matrix M M ℂ))*bell M*(Y ⊗ₖ (1 : Matrix M M ℂ))ᴴ := by
    calc
      _ = column (Y*vector M)*(column (Y*vector M))ᴴ := by rw [hy]
      _ = _ := by
        rw [← column_mul,conjTranspose_mul,bell]
        simp only [Matrix.mul_assoc]
  rw [he,overlap,show Y=(r:ℂ) • X from rfl,trace_smul,smul_eq_mul,
    Complex.normSq_mul,Complex.normSq_ofReal,
    ← sq,show r^2=(Fintype.card M:ℝ) from Real.sq_sqrt (by positivity)]
  field_simp

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem received (K : E → Matrix B A ℂ) (T : Matrix A M ℂ) :
    recv (amp K M) (column T*(column T)ᴴ) =
      ∑ e,column (K e*T)*(column (K e*T))ᴴ := by
  apply Finset.sum_congr rfl
  intro e _
  rw [amp,← column_mul,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq A] [DecidableEq B] in
theorem overlap_formula [Nonempty M] (K : E → Matrix B A ℂ) (D : G → Matrix M B ℂ)
    (T : Matrix A M ℂ) :
    (bell M*recv (amp D M) (recv (amp K M) (column T*(column T)ᴴ))).trace.re =
      (∑ e,∑ j,Complex.normSq (D j*K e*T).trace)/(Fintype.card M:ℝ) := by
  have h (X : E → Matrix (B × M) (B × M) ℂ) :
      recv (amp D M) (∑ e,X e) = ∑ e,recv (amp D M) (X e) := by
    simp only [recv,Matrix.mul_sum,Matrix.sum_mul]
    rw [Finset.sum_comm]
  rw [received,h]
  simp only [received,Matrix.mul_sum,trace_sum,Complex.re_sum,col_overlap,Finset.sum_div,
    Matrix.mul_assoc]

theorem decompose {X : Matrix (A × M) (A × M) ℂ} (hx : X.PosSemidef) (htr : X.trace=1) :
    ∃ T : A × M → Matrix A M ℂ,X=∑ i,column (T i)*(column (T i))ᴴ ∧
      ∑ i,hsSq (T i)=1 := by
  obtain ⟨Y,hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx.nonneg
  let T (i : A × M) : Matrix A M ℂ := Matrix.of fun a m => Yᴴ (a,m) i
  have he : X=∑ i,column (T i)*(column (T i))ᴴ := by
    rw [show X=Yᴴ*Y from hY]
    ext i j
    simp [Matrix.sum_apply,Matrix.mul_apply,column,T]
  refine ⟨T,he,Complex.ofReal_injective ?_⟩
  rw [he,trace_sum] at htr
  simp only [column_trace] at htr
  simp only [Complex.ofReal_sum,Bins.hs_trace,htr,Complex.ofReal_one]

omit [DecidableEq B] in
theorem from_branch [Nonempty M] {K : E → Matrix B A ℂ} {D : G → Matrix M B ℂ}
    {q : ℝ}
    (hu : ∀ T : Matrix A M ℂ,(T*Tᴴ).trace=1 →
      (∑ e,∑ j,Complex.normSq (D j*K e*T).trace) ≤ (Fintype.card M:ℝ)*q)
    {X : Matrix (A × M) (A × M) ℂ} (hx : X.PosSemidef) (htr : X.trace=1) :
    (bell M*recv (amp D M) (recv (amp K M) X)).trace.re ≤ q := by
  obtain ⟨T,rfl,hT⟩ := decompose hx htr
  have h : ∀ {I J L : Type} [Fintype I] [Fintype J] [Fintype L] (F : L → Matrix J I ℂ)
      (Y : A × M → Matrix I I ℂ),recv F (∑ i,Y i)=∑ i,recv F (Y i) := by
    intro I J L _ _ _ F Y
    simp only [recv,Matrix.mul_sum,Matrix.sum_mul]
    rw [Finset.sum_comm]
  rw [h,h,Matrix.mul_sum,trace_sum,Complex.re_sum]
  apply le_trans (b := ∑ i,hsSq (T i)*q) _ (by rw [← Finset.sum_mul,hT,one_mul])
  refine Finset.sum_le_sum fun i _ => ?_
  rw [overlap_formula,div_le_iff₀ (by positivity)]
  refine (Bins.scaled hu (T i)).trans ?_
  exact le_of_eq (by ring)

theorem mixed [Nonempty A] [Nonempty M] {K : E → Matrix B A ℂ} {D : G → Matrix M B ℂ}
    (ht : ∑ e,(K e)ᴴ*K e=1) (hd : ∑ j,(D j)ᴴ*D j=1)
    {q : ℝ} (hq : 0 ≤ q)
    (hu : ∀ C : Unit ⊕ M → Matrix A M ℂ,(∑ i,(C i)ᴴ*C i=1) → fidelity K C D ≤ q^2)
    {X : Matrix (A × M) (A × M) ℂ} (hx : X.PosSemidef) (htr : X.trace=1) :
    (bell M*recv (amp D M) (recv (amp K M) X)).trace.re ≤ q := by
  exact from_branch (pure ht hd hq hu) hx htr

open Additivity Operational Filter Topology

theorem exponential [Nonempty A] {K : E → Matrix A A ℂ}
    (ht : ∑ e,(K e)ᴴ*K e=1) (H : ℝ)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ,0 < k → (n:ℝ)*H ≤ Real.log k →
      ∀ u : ℝ,feasible (power K n) k u → u ≤ Real.exp (-((n:ℝ)*c))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ,0 < k → (n:ℝ)*H ≤ Real.log k →
      ∀ (G : Type) [Fintype G] (D : G → Matrix (Fin k) (Fin n → A) ℂ), (∑ j,(D j)ᴴ*D j=1) →
      ∀ X : Matrix ((Fin n → A) × Fin k) ((Fin n → A) × Fin k) ℂ,
        X.PosSemidef → X.trace=1 →
        (bell (Fin k)*recv (amp D (Fin k)) (recv (amp (power K n) (Fin k)) X)).trace.re ≤
          Real.exp (-((n:ℝ)*c)) := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c/2,half_pos hc,h.mono ?_⟩
  intro n hn k hk hR G _ D hd X hx htr
  let : NeZero k := ⟨hk.ne'⟩
  have htp : ∑ e,(power K n e)ᴴ*power K n e=1 :=
    prodK_tp (S := Fin n) (A := fun _ => A) (B := fun _ => A) (E := fun _ => E)
      (K := fun _ => K) (fun _ => ht)
  refine mixed htp hd (Real.exp_pos _).le (fun C hc' => ?_) hx htr
  rw [sq,← Real.exp_add,show -((n:ℝ)*(c/2)) + -((n:ℝ)*(c/2))= -((n:ℝ)*c) by ring]
  exact hn k hk hR _ (Operational.reindex hc' hd le_rfl)

end UnitaryCapacity.Generation

