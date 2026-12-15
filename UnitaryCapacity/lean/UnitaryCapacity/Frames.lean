module

public import UnitaryCapacity.Packing
public import UnitaryCapacity.Channel

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Transfer from a trace-dual frame to arbitrary joint matrix inputs. -/
namespace UnitaryCapacity.Frames
open Channel Operators Packing
open scoped ComplexOrder

section Dual
variable {A J : Type*} [Fintype A] [Fintype J] [DecidableEq J]

theorem reconstruct (D R : J → Matrix A A ℂ)
    (hcard : Fintype.card J = Fintype.card A ^ 2)
    (hd : ∀ i j, (D i*R j).trace = if i=j then 1 else 0)
    (ρ : Matrix A A ℂ) :
    (∑ i, (D i*ρ).trace • R i) = ρ := by
  classical
  let M : Matrix J (A × A) ℂ := Matrix.of fun i r => D i r.2 r.1
  let N : Matrix (A × A) J ℂ := Matrix.of fun r i => R i r.1 r.2
  let r : A × A → ℂ := fun p => ρ p.1 p.2
  have eq (i) (X : Matrix A A ℂ) :
      (∑ p : A × A, M i p*X p.1 p.2) = (D i * X).trace := by
    rw [Fintype.sum_prod_type_right,Matrix.trace]
    simp [M,Matrix.diag,Matrix.mul_apply]
  have hmn : M*N=1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact (eq i (R j)).trans (hd i j)
  let e : J ≃ A × A := Fintype.equivOfCardEq (by rw [Fintype.card_prod, hcard,pow_two])
  have hnm : N*M=1 := (Matrix.mul_eq_one_comm_of_equiv e).mp hmn
  have hv : N *ᵥ (M *ᵥ r) = r := by rw [Matrix.mulVec_mulVec,hnm, Matrix.one_mulVec]
  have he (i) : (M *ᵥ r) i = (D i*ρ).trace := eq i ρ
  ext a b
  rw [Matrix.sum_apply]
  refine Eq.trans ?_ (congrFun hv (a,b))
  change _ = ∑ i, R i a b*(M *ᵥ r) i
  exact Finset.sum_congr rfl fun i _ => by rw [he, Matrix.smul_apply,smul_eq_mul,mul_comm]

end Dual

section Sign
variable {I A : Type*} [Fintype I] [DecidableEq I]

def signs (D : Option I → Matrix A A ℂ) (x : I → Bool) :=
  ∑ i, (ch i x : ℂ) • D i

theorem ch_sum (i : Option I) : (∑ x : I → Bool, ch i x) =
    if i=none then (2:ℝ)^Fintype.card I else 0 := by
  simp_rw [ch_prod]
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool) (fun t x =>
    if i=some t then Binary.sign x else 1)]
  cases i with
  | none => simp
  | some j =>
    rw [Finset.prod_eq_zero (mem_univ j) (by simp [Binary.sign])]
    simp

theorem signs_total (D : Option I → Matrix A A ℂ) :
    (∑ x, signs D x) = (2^Fintype.card I : ℂ) • D none := by
  unfold signs
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Complex.ofReal_sum, ch_sum]
  rw [Fintype.sum_option]
  simp only [ite_true, reduceCtorEq,ite_false,Complex.ofReal_zero,zero_smul,
     Finset.sum_const_zero,add_zero,Complex.ofReal_pow,Complex.ofReal_ofNat]

omit [DecidableEq I] in
theorem signs_zero [Fintype A] [DecidableEq A] {D : Option I → Matrix A A ℂ}
    (h : D none = 1) (x : I → Bool) :
    signs D x = 1 + ∑ i, (Binary.sign (x i) : ℂ) • D (some i) := by
  rw [signs,Fintype.sum_option]
  simp [ch,h]

theorem uniform_trace [Fintype A] {D : Option I → Matrix A A ℂ}
    {τ : Matrix A A ℂ} (h : ∀ i, (D i*τ).trace = if i=none then 1 else 0)
    (x : I → Bool) : (τ*signs D x).trace = 1 := by
  rw [Matrix.trace_mul_comm, signs, Matrix.sum_mul,trace_sum]
  simp [Matrix.smul_mul,trace_smul,h,ch]

end Sign

section Blocks
variable {S : Type*} [Fintype S] [DecidableEq S]
    {A : S → Type*} [∀ t, Fintype (A t)]
    {T : S → Type*} [∀ t, Fintype (T t)] [∀ t, DecidableEq (T t)]

def expanded (D : ∀ t, Option (T t) → Matrix (A t) (A t) ℂ) (i : Rows T) :=
  tensor (fun t => D t (i t))

def jointSigns (D : ∀ t, Option (T t) → Matrix (A t) (A t) ℂ) (x : Cube T) :=
  tensor (fun t => signs (D t) (x t))

omit [∀ t, Fintype (A t)] [∀ t, DecidableEq (T t)] in
theorem signs_expand (D : ∀ t, Option (T t) → Matrix (A t) (A t) ℂ) (x : Cube T) :
    jointSigns D x = ∑ i, (factor i x : ℂ) • expanded D i := by
  unfold jointSigns signs
  rw [tensor_sum (J := fun t => Option (T t))
    (fun t i => (ch i (x t):ℂ) • D t i)]
  simp_rw [tensor_smul, factor,Complex.ofReal_prod,expanded]

omit [∀ t, DecidableEq (T t)] in
theorem full_card (hc : ∀ t, Fintype.card (Option (T t)) = Fintype.card (A t)^2) :
    Fintype.card (Rows T) = Fintype.card (∀ t, A t)^2 := by
  unfold Rows
  rw [Fintype.card_pi,Fintype.card_pi,← Finset.prod_pow]
  exact Finset.prod_congr rfl fun t _ => hc t

omit [∀ t, Fintype (T t)] in
theorem full_dual {D R : ∀ t, Option (T t) → Matrix (A t) (A t) ℂ}
    (hd : ∀ t i j, (D t i*R t j).trace = if i=j then 1 else 0)
    (i j : Rows T) : (expanded D i*expanded R j).trace = if i=j then 1 else 0 := by
  rw [expanded,expanded,tensor_mul,tensor_trace]
  simp only [hd,Fintype.prod_boole,funext_iff]

omit [∀ t, Fintype (A t)] in
theorem total_signs [∀ t, DecidableEq (A t)] [DecidableEq (∀ t,A t)]
    {D : ∀ t, Option (T t) → Matrix (A t) (A t) ℂ} (h : ∀ t, D t none = 1) :
    (∑ x, jointSigns D x) = (2^Fintype.card (Sigma T) : ℂ) • (1 : Matrix (∀ t,A t) (∀ t,A t) ℂ) := by
  unfold jointSigns
  rw [← tensor_sum (J := fun t => T t → Bool) (fun t x => signs (D t) x)]
  simp_rw [signs_total, h,tensor_smul,tensor_one,Fintype.card_sigma,Finset.prod_pow_eq_pow_sum]

def coeff (D : ∀ t, Option (T t) → Matrix (A t) (A t) ℂ)
    (ρ : Matrix (∀ t,A t) (∀ t,A t) ℂ) (i : Rows T) :=
  (expanded D i*ρ).trace.re

def size (T : S → Type*) [∀ t, Fintype (T t)] := (2:ℝ)^Fintype.card (Sigma T)

def outcome (D : ∀ t, Option (T t) → Matrix (A t) (A t) ℂ)
    (ρ : Matrix (∀ t,A t) (∀ t,A t) ℂ) (x : Cube T) :=
  (jointSigns D x*ρ).trace.re/size T

omit [DecidableEq S] [∀ t, DecidableEq (T t)] in
theorem size_pos : 0 < size T := by unfold size; positivity

omit [∀ t, DecidableEq (T t)] in
theorem outcome_formula (D : ∀ t, Option (T t) → Matrix (A t) (A t) ℂ)
    (ρ : Matrix (∀ t,A t) (∀ t,A t) ℂ) (x : Cube T) :
    (∑ i, (coeff D ρ i/size T)*factor i x) = outcome D ρ x := by
  unfold outcome
  rw [signs_expand,Matrix.sum_mul,trace_sum,Complex.re_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im,zero_mul,sub_zero,coeff]
    ring

omit [∀ t, DecidableEq (T t)] in
theorem outcome_nonneg {D : ∀ t, Option (T t) → Matrix (A t) (A t) ℂ}
    (hd : ∀ t x, (signs (D t) x).PosSemidef)
    {ρ : Matrix (∀ t,A t) (∀ t,A t) ℂ} (hρ : ρ.PosSemidef) (x : Cube T) :
    0 ≤ outcome D ρ x :=
  div_nonneg (trace_mul_nonneg (tensor_psd (fun t => hd t (x t))) hρ) size_pos.le

theorem outcome_sum [∀ t, DecidableEq (A t)] [DecidableEq (∀ t,A t)]
    {D : ∀ t, Option (T t) → Matrix (A t) (A t) ℂ} (h : ∀ t, D t none = 1)
    {ρ : Matrix (∀ t,A t) (∀ t,A t) ℂ} (hn : ρ.trace = 1) :
    (∑ x, outcome D ρ x) = 1 := by
  unfold outcome
  rw [← Finset.sum_div, ← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul,total_signs h,
    Matrix.smul_mul, Matrix.one_mul,trace_smul,smul_eq_mul,hn,mul_one]
  rw [← show ((size T : ℝ):ℂ)=2^Fintype.card (Sigma T) by simp [size],
    Complex.ofReal_re, div_self size_pos.ne']

theorem reconstruct_full {D R : ∀ t, Option (T t) → Matrix (A t) (A t) ℂ}
    (hc : ∀ t, Fintype.card (Option (T t)) = Fintype.card (A t)^2)
    (hd : ∀ t i j, (D t i*R t j).trace = if i=j then 1 else 0)
    (hs : ∀ t i, (D t i).IsHermitian)
    {ρ : Matrix (∀ t,A t) (∀ t,A t) ℂ} (hρ : ρ.IsHermitian) :
    (∑ i, (coeff D ρ i : ℂ) • expanded R i) = ρ := by
  have h (i : Rows T) : (coeff D ρ i:ℂ) = (expanded D i * ρ).trace :=
    trace_real (tensor_self (fun t => hs t (i t))) hρ
  simp_rw [h]
  exact reconstruct _ _ (full_card hc) (full_dual hd) _

end Blocks

section Site
variable {A B E I J L : Type*} [Fintype A] [Fintype B] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] [Fintype J]

omit [DecidableEq E] in
theorem change_gram (X : J → Matrix E E ℂ) (M : Matrix J L ℝ) :
    gram M (hsGram X) = hsGram (fun l => ∑ j, (M j l : ℂ) • X j) := by
  ext i j
  rw [gram_entries]
  simp only [hsGram, Matrix.of_apply, conjTranspose_sum,conjTranspose_smul,
    Matrix.sum_mul, Matrix.smul_mul,Matrix.mul_smul,
    trace_sum,trace_smul,smul_eq_mul, Complex.re_sum,Complex.star_def,
    Complex.conj_ofReal, Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def cylinder (K : E → Matrix B A ℂ) (r : E → ℝ) (R : Option I → Matrix A A ℂ)
    (V : Option I → Matrix B B ℂ) (q : Pair I) := weighted K r (R q.1) (V q.2)

def column (K : E → Matrix B A ℂ) (r : E → ℝ) (R : Option I → Matrix A A ℂ)
    (V : Option I → Matrix B B ℂ) (i : Packing.Basis I) := weighted K r (R i.1) (signs V i.2)

theorem physical_gram (K : E → Matrix B A ℂ) (r : E → ℝ)
    (R : Option I → Matrix A A ℂ) (V : Option I → Matrix B B ℂ) :
    gram push (hsGram (cylinder K r R V)) = hsGram (column K r R V) := by
  rw [change_gram]
  congr 1
  ext1 i
  rw [column,signs,weighted_sum_right]
  simp [Fintype.sum_prod_type_right,push,rows,cylinder,ite_smul]

end Site

section Many
variable {S : Type*} [Fintype S] [DecidableEq S]
    {T A B E : S → Type*}
    [∀ t, Fintype (T t)] [∀ t, DecidableEq (T t)]
    [∀ t, Fintype (A t)] [∀ t, Fintype (B t)]
    [∀ t, Fintype (E t)] [∀ t, DecidableEq (E t)] [DecidableEq (∀ t, E t)]

def measure (V : ∀ t, Option (T t) → Matrix (B t) (B t) ℂ) (y : Cube T) :=
  ((size T : ℂ)⁻¹) • jointSigns V y

def allColumns (K : ∀ t, E t → Matrix (B t) (A t) ℂ) (r : ∀ t, E t → ℝ)
    (R : ∀ t, Option (T t) → Matrix (A t) (A t) ℂ)
    (V : ∀ t, Option (T t) → Matrix (B t) (B t) ℂ)
    (i : Rows T × Cube T) :=
  tensor (fun t => column (K t) (r t) (R t) (V t) (i.1 t,i.2 t))

omit [DecidableEq (∀ t, E t)] in
theorem columns_gram (K : ∀ t, E t → Matrix (B t) (A t) ℂ) (r : ∀ t, E t → ℝ)
    {R : ∀ t, Option (T t) → Matrix (A t) (A t) ℂ}
    {V : ∀ t, Option (T t) → Matrix (B t) (B t) ℂ}
    (hR : ∀ t i, (R t i).IsHermitian) (hV : ∀ t x, (signs (V t) x).PosSemidef) :
    hsGram (allColumns K r R V) =
    block (fun t => gram push (hsGram (cylinder (K t) (r t) (R t) (V t)))) := by
  simp_rw [physical_gram]
  ext i j
  exact tensor_hs (fun t => weighted_self (K t) (r t) (hR t (i.1 t)) (hV t (i.2 t)).1)
    (fun t => weighted_self (K t) (r t) (hR t (j.1 t)) (hV t (j.2 t)).1)

theorem joint_expansion (K : ∀ t, E t → Matrix (B t) (A t) ℂ) (r : ∀ t, E t → ℝ)
    (R : ∀ t, Option (T t) → Matrix (A t) (A t) ℂ)
    (V : ∀ t, Option (T t) → Matrix (B t) (B t) ℂ) (c : Rows T → ℝ) (h : Cube T → ℝ) :
    weighted (prodK K) (prodR r) (∑ i, (c i:ℂ) • expanded R i) (avg (measure V) h) =
    ∑ i : Rows T × Cube T, ((c i.1/size T*h i.2 : ℝ):ℂ) • allColumns K r R V i := by
  have ha : avg (measure V) h = ∑ y, ((h y:ℂ)*(size T:ℂ)⁻¹) • jointSigns V y := by
    simp [avg,measure,smul_smul]
  rw [ha,weighted_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weighted_sum_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [expanded, jointSigns, weighted_tensor,smul_smul]
  simp only [allColumns,column]
  congr 1
  push_cast
  ring

variable {V : ∀ t, Option (T t) → Matrix (B t) (B t) ℂ}

omit [∀ t, DecidableEq (T t)] in
theorem measure_pos (hp : ∀ t x, (signs (V t) x).PosSemidef) (y : Cube T) :
    (measure V y).PosSemidef :=
  (tensor_psd fun t => hp t (y t)).smul (inv_nonneg.mpr
    (Complex.nonneg_iff.mpr ⟨size_pos.le, rfl⟩ : 0 ≤ (size T:ℂ)))

omit [∀ t, Fintype (B t)] in
theorem measure_total [∀ t, DecidableEq (B t)] [DecidableEq (∀ t, B t)]
    (h : ∀ t, V t none = 1) : (∑ y, measure V y) = 1 := by
  unfold measure
  rw [← Finset.smul_sum, total_signs h, smul_smul,
    ← show (size T:ℂ) = 2^Fintype.card (Sigma T) by simp [size],
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr size_pos.ne'),one_smul]

theorem measure_uniform {τ : ∀ t, Matrix (B t) (B t) ℂ}
    (h : ∀ t i, (V t i*τ t).trace = if i=none then 1 else 0)
    (y : Cube T) : (tensor τ*measure V y).trace.re = (size T)⁻¹ := by
  rw [measure,jointSigns,Matrix.mul_smul,tensor_mul,trace_smul, tensor_trace]
  simp_rw [fun t => uniform_trace (h t) (y t)]
  simp [← Complex.ofReal_inv]

theorem inverse_cost [∀ t, DecidableEq (B t)] [DecidableEq (∀ t, B t)]
    (hp : ∀ t x, (signs (V t) x).PosSemidef)
    (h : ∀ t, V t none = 1) {τ : ∀ t, Matrix (B t) (B t) ℂ}
    (hu : ∀ t i, (V t i*τ t).trace = if i=none then 1 else 0)
    {f : Cube T → ℝ} (hf : ∀ y, 0 < f y) (hn : ∑ y, (f y)⁻¹ ^ 2 = size T)
    {L : Matrix (∀ t, B t) (∀ t, B t) ℂ} (hl : L.IsHermitian) (hs : L*L = tensor τ) :
    (L*(avg (measure V) f)⁻¹*L*(avg (measure V) f)⁻¹).trace.re ≤ 1 := by
  refine (receiver_cost (measure_pos hp) (measure_total h) hf hl).trans ?_
  simp_rw [hs, measure_uniform hu]
  rw [← Finset.mul_sum,hn, inv_mul_cancel₀ size_pos.ne']

end Many

section Projection
variable {A B E I : Type*} [Fintype A] [Fintype B] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I]

omit [DecidableEq E] in
/-- Orthogonal projection onto the reference line has minimal squared distance. -/
theorem off_line (X S : Matrix E E ℂ) (hs : S.IsHermitian)
    (h1 : (S*S).trace=1) {m : ℝ} (hm : (S*X).trace=(m:ℂ)) (b : ℂ) :
    hsSq (X - b • S) = hsSq X - m^2 + ((b.re-m)^2 + b.im^2) := by
  have h' : (Xᴴ*S).trace = (m:ℂ) := by
    have h := congrArg star hm
    rw [← trace_conjTranspose,conjTranspose_mul,hs.eq] at h
    simpa using h
  rw [hsSq, conjTranspose_sub, conjTranspose_smul,hs.eq,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_sub,Matrix.smul_mul, Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_smul,trace_sub,trace_sub,trace_sub,trace_smul,trace_smul,trace_smul,
    trace_smul,h1, h',hm]
  simp [hsSq,Complex.mul_re]
  ring

def centre (i j : Option I) : ℝ :=
  if i=j then (if i=none then 1 else Binary.z) else 0

def synthesis (K : E → Matrix B A ℂ) (r : E → ℝ) (R : Option I → Matrix A A ℂ)
    (V : Option I → Matrix B B ℂ) (w : Pair I → ℝ) :=
  ∑ q, (w q:ℂ) • cylinder K r R V q

theorem centre_projection {K : E → Matrix B A ℂ} {r : E → ℝ}
    {R : Option I → Matrix A A ℂ} {V : Option I → Matrix B B ℂ}
    (hr : ∀ k, 0 < r k)
    (hc : ∀ i j, (V j*recv K (R i)).trace=(centre i j:ℂ)) (w : Pair I → ℝ) :
    (root r*synthesis K r R V w).trace = (first (fun i j => w (i,j)):ℂ) := by
  rw [synthesis, Matrix.mul_sum,trace_sum, Fintype.sum_prod_type]
  simp only [Matrix.mul_smul,trace_smul,cylinder,weighted_trace _ hr,hc, smul_eq_mul]
  simp [first,centre,Fintype.sum_option,mul_comm Binary.z,Finset.sum_mul,apply_ite]

theorem local_bound {K : E → Matrix B A ℂ} {r : E → ℝ}
    {R : Option I → Matrix A A ℂ} {V : Option I → Matrix B B ℂ}
    (hr : ∀ k, 0 < r k) (h1 : (spec r).trace=1)
    (hc : ∀ i j, (V j*recv K (R i)).trace=(centre i j:ℂ)) (w : Pair I → ℝ)
    (hb : ∃ b : ℂ, hsSq (synthesis K r R V w - b • root r) ≤ budget (fun i j => w (i,j))) :
    form (hsGram (cylinder K r R V)) w ≤
      first (fun i j => w (i,j)) ^ 2 + budget (fun i j => w (i,j)) := by
  obtain ⟨b,hb⟩ := hb
  rw [off_line _ _ (root_self r) (by rw [root_sq,h1]) (centre_projection hr hc w)] at hb
  rw [form_eq, hsGram_form]
  change hsSq (synthesis K r R V w) ≤ _
  linarith only [hb, sq_nonneg (b.re - first (fun i j => w (i,j))),sq_nonneg b.im]

end Projection

section Transfer

variable {S : Type*} [Fintype S] [DecidableEq S]
    {T A B E : S → Type*}
    [∀ t, Fintype (T t)] [∀ t, DecidableEq (T t)]
    [∀ t, Fintype (A t)] [∀ t, Fintype (B t)] [∀ t, Fintype (E t)]
    [∀ t, DecidableEq (A t)] [∀ t, DecidableEq (B t)] [∀ t, DecidableEq (E t)]
    [DecidableEq (∀ t,A t)] [DecidableEq (∀ t,B t)] [DecidableEq (∀ t,E t)]

/-- From trace-dual sign frames and one local residual quadratic inequality at
each site to a single joint filter. The state may be entangled across all sites.
The receiver bound is given for any Hermitian square root of its reference. -/
theorem finite_criterion
    {K : ∀ t, E t → Matrix (B t) (A t) ℂ} {r : ∀ t, E t → ℝ}
    {D R : ∀ t, Option (T t) → Matrix (A t) (A t) ℂ}
    {V : ∀ t, Option (T t) → Matrix (B t) (B t) ℂ}
    (hr : ∀ t k, 0 < r t k) (he : ∀ t, env (K t) (R t none) = spec (r t))
    (hcard : ∀ t, Fintype.card (Option (T t)) = Fintype.card (A t)^2)
    (hd : ∀ t i j, (D t i*R t j).trace = if i=j then 1 else 0)
    (hD : ∀ t i, (D t i).IsHermitian) (hR : ∀ t i, (R t i).IsHermitian)
    (hd₀ : ∀ t, D t none=1) (hv₀ : ∀ t, V t none=1)
    (hDP : ∀ t x, (signs (D t) x).PosSemidef)
    (hVP : ∀ t y, (signs (V t) y).PosSemidef)
    (hc : ∀ t i j, (V t j*recv (K t) (R t i)).trace=(centre i j:ℂ))
    (hb : ∀ t (w : Pair (T t) → ℝ), ∃ b : ℂ,
      hsSq (synthesis (K t) (r t) (R t) (V t) w - b • root (r t)) ≤
      budget (fun i j => w (i,j)))
    {ρ : Matrix (∀ t,A t) (∀ t,A t) ℂ} (hρ : ρ.PosSemidef) (hn : ρ.trace=1) :
    ∃ h : Cube T → ℝ, (∀ y, 0 < h y) ∧
      (∑ y, (tensor (fun t => recv (K t) (R t none))*measure V y).trace.re * (h y)⁻¹^2) = 1 ∧
      hsSq (weighted (prodK K) (prodR r) ρ (avg (measure V) h)) ≤ 1 ∧
      (avg (measure V) h).PosDef ∧
      ∀ L : Matrix (∀ t,B t) (∀ t,B t) ℂ, L.IsHermitian →
        L*L = tensor (fun t => recv (K t) (R t none)) →
        (L*(avg (measure V) h)⁻¹*L*(avg (measure V) h)⁻¹).trace.re ≤ 1 := by
  have hu (t) (i) : (V t i * recv (K t) (R t none)).trace = if i=none then 1 else 0 := by
    rw [hc]; cases i <;> simp [centre]
  have h1 (t) : (spec (r t)).trace = 1 := by
    rw [← he,env,joint_trace,← hv₀ t,hu]
    simp
  have hp (x : Cube T) : 0 ≤ ∑ i, (coeff D ρ i/size T)*factor i x := by
    rw [outcome_formula]
    exact outcome_nonneg hDP hρ x
  have hsum : ∑ x, ∑ i, (coeff D ρ i/size T)*factor i x = 1 := by
    simp_rw [outcome_formula]
    exact outcome_sum hd₀ hn
  obtain ⟨h,hpos,hs,hg⟩ := transfer
    (fun t => hsGram_psd (cylinder (K t) (r t) (R t) (V t)))
    (fun t w => local_bound (hr t) (h1 t) (hc t) w (hb t w))
    (fun i => coeff D ρ i/size T) hp hsum
  refine ⟨h,hpos,?_,?_,avg_strict (measure_pos hVP) (measure_total hv₀) hpos,
    fun _ hl hs' => inverse_cost hVP hv₀ hu hpos hs hl hs'⟩
  · simp_rw [measure_uniform hu]
    rw [← Finset.mul_sum,hs]
    exact inv_mul_cancel₀ size_pos.ne'
  · have hrec := reconstruct_full hcard hd hD hρ.1
    rw [← columns_gram _ _ hR hVP, form_eq, hsGram_form] at hg
    rw [← hrec, joint_expansion]
    exact hg

end Transfer

end UnitaryCapacity.Frames

