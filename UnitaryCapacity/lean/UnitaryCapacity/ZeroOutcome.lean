module

public import UnitaryCapacity.Stationary

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! A measurement proof of the complementary positivity test of
Siddhu and Singh–Datta. We use a binary effect of positive probability
at the reference and zero probability at a singular output. -/
namespace UnitaryCapacity.ZeroOutcome
open Operators Channel Spectral Stationary Quadratic Measurement
open scoped ComplexOrder Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]

def segment (t : ℝ) (X Y : Matrix A A ℂ) :=
  ((1-t:ℝ):ℂ) • X + (t:ℂ) • Y

omit [DecidableEq A] in
theorem normalized {X Y : Matrix A A ℂ} (hx : X.trace=1) (hy : Y.trace=1) (t : ℝ) :
    (segment t X Y).trace=1 := by
  rw [segment,trace_add,trace_smul,trace_smul,hx,hy,smul_eq_mul,smul_eq_mul]
  push_cast
  ring

omit [Fintype A] [DecidableEq A] in
theorem positive {X Y : Matrix A A ℂ} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1) : (segment t X Y).PosSemidef :=
  (hx.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hu))).add
    (hy.smul (Complex.zero_le_real.mpr hl))

omit [Fintype A] [DecidableEq A] in
theorem definite {X Y : Matrix A A ℂ} (hx : X.PosSemidef) (hy : Y.PosDef)
    {t : ℝ} (hl : 0 < t) (hu : t ≤ 1) : (segment t X Y).PosDef :=
  Matrix.PosDef.posSemidef_add (hx.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hu)))
    (hy.smul (Complex.zero_lt_real.mpr hl))

theorem trace_value (X Y Z : Matrix A A ℂ) (t : ℝ) :
    (segment t X Y*Z).trace.re =
      (1-t)*(X*Z).trace.re+t*(Y*Z).trace.re := by
  simp [segment,Matrix.add_mul,trace_add,trace_smul,Complex.mul_re]

theorem lower_entropy {X Y : Matrix A A ℂ} (hx : X.PosSemidef)
    (tx : X.trace=1) (ty : Y.trace=1) {t : ℝ} (hu : t ≤ 1)
    (hd : (segment t X Y).PosDef) :
    (1-t)*entropy X+t*entropy Y+t*rel Y (segment t X Y) ≤ entropy (segment t X Y) := by
  have h := mul_nonneg (sub_nonneg.mpr hu) (rel_nonneg hx hd tx (normalized tx ty t))
  simp only [rel] at h ⊢
  conv_rhs => rw [entropy,trace_value]
  linarith

theorem upper_entropy {X Y : Matrix A A ℂ} (hx : X.PosDef) (hy : Y.PosSemidef)
    (tx : X.trace=1) (ty : Y.trace=1) {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1) :
    entropy (segment t X Y) ≤ (1-t)*entropy X-t*(Y*cfc Real.log X).trace.re := by
  have h := rel_nonneg (positive hx.posSemidef hy hl hu) hx (normalized tx ty t) tx
  rw [rel,trace_value] at h
  conv_rhs => rw [entropy]
  linarith

theorem signal {σ ω P : Matrix A A ℂ}
    (hσ : σ.PosDef) (hs : σ.trace=1) (hω : ω.PosSemidef) (hw : ω.trace=1)
    (hp : P.PosSemidef) (hq : (1-P).PosSemidef)
    (hz : (ω*P).trace.re=0) (ha : 0 < (σ*P).trace.re)
    {t : ℝ} (hl : 0 < t) (hu : t < 1) :
    let a := (σ*P).trace.re;
    -a*Real.log t-a ≤ rel σ (segment t ω σ) := by
  intro a
  let F : Bool → Matrix A A ℂ := fun i => if i then P else 1-P
  have hf (i) : (F i).PosSemidef := by cases i;exact hq;exact hp
  have hF : ∑ i,F i=1 := by simp [F]
  have hn : (σ*(1-P)).trace.re = 1-a := by
    rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,hs,Complex.sub_re];rfl
  have he : (segment t ω σ * P).trace.re=t*a := by
    rw [trace_value,hz,mul_zero,zero_add]
  have he' : (segment t ω σ * (1-P)).trace.re=1-t*a := by
    rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,normalized hw hs,Complex.sub_re,he];rfl
  have h₁ : 0 < a := ha
  have h₂ : 0 ≤ 1-a := by rw [← hn];exact trace_mul_nonneg hσ.posSemidef hq
  have h₃ : 0 < t*a := mul_pos hl h₁
  have h₄ : 0 < 1-t*a := sub_pos.mpr ((mul_lt_of_lt_one_left h₁ hu).trans_le
    (sub_nonneg.mp h₂))
  have hb (i) : 0 < outcome (segment t ω σ) F i := by
    cases i
    · change 0 < (segment t ω σ*(1-P)).trace.re;rw [he'];exact h₄
    change 0 < (segment t ω σ*P).trace.re;rw [he];exact h₃
  refine le_trans ?_ (data_processing hf hF hσ.posSemidef (definite hω hσ hl hu.le) hb)
  simp only [divergence,Fintype.sum_bool,outcome,F,ite_true,Bool.false_eq_true,ite_false,
    hn,he,he']
  change _ ≤ a*(Real.log a-Real.log (t*a))+
    (1-a)*(Real.log (1-a)-Real.log (1-t*a))
  rw [Real.log_mul hl.ne' h₁.ne']
  linarith [log_minor h₂ h₄]

theorem parameter {a : ℝ} (ha : 0 < a) (L : ℝ) :
    ∃ t : ℝ,0 < t ∧ t < 1 ∧ L < -a*Real.log t-a := by
  have h : 0 < (|L|+1)/a := by positivity
  refine ⟨Real.exp (-2-(|L|+1)/a),Real.exp_pos _,Real.exp_lt_one_iff.mpr (by linarith),?_⟩
  rw [Real.log_exp]
  linarith [mul_div_cancel₀ (|L|+1) ha.ne',le_abs_self L]

variable {B E : Type} [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]

omit [DecidableEq A] [DecidableEq E] in
theorem image (K : E → Matrix B A ℂ) (t : ℝ) (X Y : Matrix A A ℂ) :
    recv K (segment t X Y)=segment t (recv K X) (recv K Y) ∧
    env K (segment t X Y)=segment t (env K X) (env K Y) := by
  change recvL K _=segment t (recvL K X) (recvL K Y) ∧
    envL K _=segment t (envL K X) (envL K Y)
  simp only [segment,map_add,map_smul,and_self]

theorem negative {K : E → Matrix B A ℂ} {ψ θ : Matrix A A ℂ} {P : Matrix E E ℂ}
    (ht : ∑ e,(K e)ᴴ*K e=1) (hψ : ψ.PosSemidef) (hp : ψ.trace=1)
    (hθ : θ.PosSemidef) (hs : θ.trace=1)
    (hv : coherent K ψ=0) (hd : (recv K ψ).PosDef) (he : (env K θ).PosDef)
    (hP : P.PosSemidef) (hP' : (1-P).PosSemidef)
    (hz : (env K ψ*P).trace.re=0) (ha : 0 < (env K θ*P).trace.re) :
    ∃ t : ℝ,0 < t ∧ t < 1 ∧ (segment t ψ θ).PosSemidef ∧
      (segment t ψ θ).trace=1 ∧ coherent K (segment t ψ θ) < 0 := by
  have tn {X : Matrix A A ℂ} (hx : Matrix.trace X=1) : (recv K X).trace=1 := (recv_trace ht _).trans hx
  have te {X : Matrix A A ℂ} (hx : Matrix.trace X=1) : (env K X).trace=1 := by
    rw [env,joint_trace,Matrix.one_mul,tn hx]
  obtain ⟨t,hl,hu,hlog⟩ := parameter ha
    (- (recv K θ * cfc Real.log (recv K ψ)).trace.re-entropy (env K θ))
  have H := hlog.trans_le (signal he (te hs) (env_pos K hψ) (te hp) hP hP' hz ha hl hu)
  have hz' := upper_entropy hd (recv_pos K hθ) (tn hp) (tn hs) hl.le hu.le
  have he' := lower_entropy (env_pos K hψ) (te hp) (te hs) hu.le
    (definite (env_pos K hψ) he hl hu.le)
  refine ⟨t,hl,hu,positive hψ hθ hl.le hu.le,normalized hp hs t,?_⟩
  rw [coherent,(image K t ψ θ).1,(image K t ψ θ).2]
  rw [coherent,sub_eq_zero] at hv
  rw [hv] at hz'
  linarith [mul_lt_mul_of_pos_left H hl]

end UnitaryCapacity.ZeroOutcome

