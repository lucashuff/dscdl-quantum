module

public import UnitaryCapacity.Quadratic
public import UnitaryCapacity.Channel

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Stationarity of the coherent information. The differential identity
is obtained from the quadratic comparison and signed perturbations. -/
namespace UnitaryCapacity.Stationary
open Operators Channel Spectral Quadratic
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]

def recvL (K : E → Matrix B A ℂ) : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun := recv K
  map_add' X Y := by simp [recv,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' c X := by simp [recv,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

omit [Fintype B] in
theorem recv_self (K : E → Matrix B A ℂ) {X : Matrix A A ℂ} (hx : X.IsHermitian) :
    (recv K X).IsHermitian := by
  rw [Matrix.IsHermitian,recv,Matrix.conjTranspose_sum]
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,hx.eq,Matrix.mul_assoc]

variable [DecidableEq B]

def envL (K : E → Matrix B A ℂ) : Matrix A A ℂ →ₗ[ℂ] Matrix E E ℂ where
  toFun := env K
  map_add' X Y := by
    ext i j
    simp [env,joint,Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by
    ext i j
    simp [env,joint,Matrix.mul_smul,Matrix.smul_mul]

omit [Fintype E] in
theorem env_self (K : E → Matrix B A ℂ) {X : Matrix A A ℂ} (hx : X.IsHermitian) :
    (env K X).IsHermitian := joint_self K hx Matrix.isHermitian_one

theorem env_pos (K : E → Matrix B A ℂ) {X : Matrix A A ℂ} (hx : X.PosSemidef) :
    (env K X).PosSemidef := joint_pos K hx Matrix.PosSemidef.one

theorem log_self {T : Type*} [Fintype T] [DecidableEq T] {X : Matrix T T ℂ}
    (h : X.IsHermitian) : (cfc Real.log X).IsHermitian := by
  rw [fc_diag h]
  exact Matrix.isHermitian_mul_mul_conjTranspose _ (diagR_self _)

variable [DecidableEq E]

def coherent (K : E → Matrix B A ℂ) (X : Matrix A A ℂ) :=
  entropy (recv K X) - entropy (env K X)

def tangent (K : E → Matrix B A ℂ) (θ : Matrix A A ℂ) :
    Matrix A A ℂ →ₗ[ℂ] ℂ where
  toFun X := (envL K X * cfc Real.log (env K θ)).trace -
    (recvL K X * cfc Real.log (recv K θ)).trace
  map_add' X Y := by simp only [map_add,Matrix.add_mul,trace_add]; ring
  map_smul' c X := by simp only [map_smul,Matrix.smul_mul,trace_smul,
    RingHom.id_apply,smul_eq_mul,mul_sub]

theorem tangent_apply (K : E → Matrix B A ℂ) (θ X : Matrix A A ℂ) :
    tangent K θ X = (env K X * cfc Real.log (env K θ)).trace -
      (recv K X * cfc Real.log (recv K θ)).trace := rfl

theorem tangent_real (K : E → Matrix B A ℂ) {θ X : Matrix A A ℂ}
    (hθ : θ.IsHermitian) (hx : X.IsHermitian) :
    ((tangent K θ X).re:ℂ) = tangent K θ X := by
  rw [tangent_apply,Complex.sub_re,Complex.ofReal_sub,
    trace_real (env_self K hx) (log_self (env_self K hθ)),
    trace_real (recv_self K hx) (log_self (recv_self K hθ))]

theorem coherent_eq (K : E → Matrix B A ℂ) (θ X : Matrix A A ℂ) :
    coherent K X = (tangent K θ X).re - rel (recv K X) (recv K θ) +
      rel (env K X) (env K θ) := by
  rw [tangent_apply,Complex.sub_re,coherent,rel,rel]
  ring

theorem tangent_at (K : E → Matrix B A ℂ) (θ : Matrix A A ℂ) :
    (tangent K θ θ).re = coherent K θ := by
  rw [coherent_eq K θ θ,rel_self,rel_self,sub_zero,add_zero]

theorem coherent_le {K : E → Matrix B A ℂ} {θ X : Matrix A A ℂ}
    (h : rel (env K X) (env K θ) ≤ rel (recv K X) (recv K θ)) :
    coherent K X ≤ (tangent K θ X).re := by
  rw [coherent_eq K θ]
  linarith

theorem hsSq_scale {I : Type*} [Fintype I] (r : ℝ) (X : Matrix I I ℂ) :
    hsSq ((r:ℂ) • X) = r^2*hsSq X := by
  simp only [hsSq_entries,Matrix.smul_apply,smul_eq_mul,Complex.normSq_mul,
    Complex.normSq_ofReal,Finset.mul_sum,sq]

theorem small_parameter {a b c d : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 < d) :
    ∃ r : ℝ, 0 < r ∧ r*b ≤ d ∧ r*c < a := by
  let r := min (d/(b+1)) (a/(c+1))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  refine ⟨r,hr,?_,?_⟩
  · have := (le_div_iff₀ (show 0 < b+1 by positivity)).mp (min_le_left _ (a/(c+1)) :
      r ≤ d/(b+1))
    nlinarith
  · have := (le_div_iff₀ (show 0 < c+1 by positivity)).mp (min_le_right (d/(b+1)) _ :
      r ≤ a/(c+1))
    nlinarith

variable [DecidableEq A]

theorem positive_step {θ X : Matrix A A ℂ} {d r : ℝ}
    (hf : (d:ℂ) • (1 : Matrix A A ℂ) ≤ θ) (hx : X.IsHermitian)
    (hr : 0 < r) (hs : r*‖X‖ ≤ d) : (θ + (r:ℂ) • X).PosSemidef := by
  have h : ‖(r:ℂ) • X‖ ≤ d := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact hs
  have low := lower (hx.smul (show IsSelfAdjoint (r:ℂ) by simp [IsSelfAdjoint])) h
  rw [neg_smul] at low
  exact (le_trans (by rw [add_neg_cancel] : (0 : Matrix A A ℂ) ≤ (d:ℂ) • 1 + -((d:ℂ) • 1))
    (add_le_add hf low)).posSemidef

theorem direction_le {K : E → Matrix B A ℂ} {θ X : Matrix A A ℂ} {d : ℝ}
    (htp : ∑ k, (K k)ᴴ*K k = 1) (ht : θ.trace=1) (hd : 0 < d)
    (hf : (d:ℂ) • (1 : Matrix A A ℂ) ≤ θ) (ha : (recv K θ).PosDef)
    (hb : (env K θ).PosDef)
    (hmax : ∀ M : Matrix A A ℂ, M.PosSemidef → M.trace=1 → coherent K M ≤ coherent K θ)
    (hx : X.IsHermitian) (h0 : X.trace=0) :
    (tangent K θ X).re ≤ 0 := by
  by_contra! hh
  obtain ⟨r,hr,h₁,h₂⟩ := small_parameter hh (norm_nonneg X)
    (mul_nonneg (bound_pos ha) (hsSq_nonneg (recv K X))) hd
  let M := θ + (r:ℂ) • X
  have hM : M.PosSemidef := positive_step hf hx hr h₁
  have hn : M.trace=1 := by simp [M,ht,h0]
  have h₃ := rel_nonneg (env_pos K hM) hb
    ((env_trace htp _).trans hn) ((env_trace htp _).trans ht)
  have h₄ := (sandwich (recv_pos K hM) ha
    ((recv_trace htp _).trans hn) ((recv_trace htp _).trans ht)).2
  have he : recv K M - recv K θ = (r:ℂ) • recv K X := by
    change recvL K (θ + (r:ℂ) • X) - recvL K θ = (r:ℂ) • recvL K X
    rw [map_add,map_smul,add_sub_cancel_left]
  rw [he,hsSq_scale] at h₄
  have h₅ := hmax M hM hn
  have he' : (tangent K θ M).re = coherent K θ + r*(tangent K θ X).re := by
    unfold M
    rw [map_add,map_smul,Complex.add_re,tangent_at,smul_eq_mul,Complex.mul_re]
    simp
  rw [coherent_eq K θ M,he'] at h₅
  nlinarith [mul_lt_mul_of_pos_left h₂ hr]

omit [DecidableEq A] in
theorem extend_linear {L : Matrix A A ℂ →ₗ[ℂ] ℂ} {H : ℂ}
    (h : ∀ X : Matrix A A ℂ, X.IsHermitian → L X = X.trace * H) (X : Matrix A A ℂ) :
    L X = X.trace * H := by
  have hx : (X+Xᴴ).IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_add,conjTranspose_conjTranspose,add_comm]
  have hy : (Complex.I • (X-Xᴴ)).IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,
      Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub]
  have u := h _ hx
  have v := h _ hy
  rw [map_add,trace_add] at u
  rw [map_smul,map_sub,trace_smul,trace_sub,smul_eq_mul,smul_eq_mul] at v
  have v' : L X - L Xᴴ = (X.trace - Xᴴ.trace)*H := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [v,mul_assoc]
  linear_combination u/2+v'/2

theorem stationary {K : E → Matrix B A ℂ} {θ : Matrix A A ℂ} {d : ℝ}
    (htp : ∑ k, (K k)ᴴ*K k = 1) (ht : θ.trace=1) (hd : 0 < d)
    (hf : (d:ℂ) • (1 : Matrix A A ℂ) ≤ θ) (ha : (recv K θ).PosDef)
    (hb : (env K θ).PosDef)
    (hmax : ∀ M : Matrix A A ℂ, M.PosSemidef → M.trace=1 → coherent K M ≤ coherent K θ)
    (X : Matrix A A ℂ) : tangent K θ X = X.trace * (coherent K θ:ℂ) := by
  refine extend_linear ?_ X
  intro Y hy
  have hθ := (of_floor hd hf).isHermitian
  let Z := Y - Y.trace • θ
  have hh : IsSelfAdjoint Y.trace := by
    rw [IsSelfAdjoint,← Matrix.trace_conjTranspose,hy.eq]
  have hz : Z.IsHermitian := hy.sub (hθ.smul hh)
  have ht' : Z.trace=0 := by simp [Z,ht]
  have h1 := direction_le htp ht hd hf ha hb hmax hz ht'
  have h2 := direction_le htp ht hd hf ha hb hmax hz.neg (by simp [ht'])
  rw [map_neg,Complex.neg_re] at h2
  have he : tangent K θ Z = 0 := by
    rw [← tangent_real K hθ hz,show (tangent K θ Z).re=0 by linarith,Complex.ofReal_zero]
  unfold Z at he
  rw [map_sub,map_smul,smul_eq_mul,← tangent_real K hθ hθ,tangent_at] at he
  exact sub_eq_zero.mp he

end UnitaryCapacity.Stationary
