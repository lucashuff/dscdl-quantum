import BoundGame
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Complex strategies for the finite Tiles game

All products of local operators are Mathlib Kronecker products. We use the
standard product basis throughout, including for partial transposition.
-/

open scoped BigOperators Kronecker ComplexOrder Matrix
open Finset BoundGame

noncomputable section
namespace PPTGame

variable {I T : Type}

section Interpretation

/-- Amplitude column t in the product basis. -/
def amplitudes (S : State I T) : Matrix (I × I) T ℂ :=
  Matrix.of fun p t => (S t p.1 p.2 : ℂ)

/-- The effect for one label. Its weight may vanish. -/
def effect (F : Frame I) (a : F.L) : Matrix I I ℂ :=
  (F.w a : ℂ) • Matrix.vecMulVec (fun i => (F.x a i : ℂ)) (star fun i => (F.x a i : ℂ))

theorem effect_entry (F : Frame I) (a : F.L) (i j : I) :
    effect F a i j = ↑(F.w a * (F.x a i * F.x a j)) := by
  simp [effect, Matrix.vecMulVec]

theorem effect_psd [Finite I] (F : Frame I) (a : F.L) : (effect F a).PosSemidef := by
  apply (Matrix.posSemidef_vecMulVec_self_star _).smul
  rw [← Complex.ofReal_ratCast, Complex.zero_le_real]
  exact_mod_cast F.hw a

theorem effect_sum [DecidableEq I] {F : Frame I} (h : F.gives BoundGame.diag) :
    ∑ a, effect F a = 1 := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [effect_entry, ← Rat.cast_sum, h i j]
  simp only [BoundGame.diag, Matrix.one_apply]
  split <;> simp

theorem labels_nonempty [Nonempty I] [DecidableEq I] {F : Frame I}
    (h : F.gives BoundGame.diag) : Nonempty F.L := by
  obtain ⟨i⟩ := ‹Nonempty I›
  by_contra! he
  have := h i i
  simp [BoundGame.diag] at this

variable [Fintype I] [Fintype T]

/-- Used with Alive, which guarantees a strictly positive denominator. -/
def density (S : State I T) : Matrix (I × I) (I × I) ℂ :=
  (S.mass : ℂ)⁻¹ • (amplitudes S * (amplitudes S)ᴴ)

theorem density_entry (S : State I T) (i j a b : I) :
    density S (i,j) (a,b) = ↑((∑ t, S t i j * S t a b) / S.mass) := by
  simp [density, amplitudes, Matrix.mul_apply, div_eq_inv_mul]

theorem density_psd {S : State I T} (h : Alive S) : (density S).PosSemidef := by
  apply (Matrix.posSemidef_self_mul_conjTranspose _).smul
  rw [← Rat.cast_inv, ← Complex.ofReal_ratCast, Complex.zero_le_real]
  exact_mod_cast (inv_nonneg.mpr h.pos.le)

theorem density_trace {S : State I T} (h : Alive S) : (density S).trace = 1 := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, density_entry, ← Rat.cast_sum]
  suffices (∑ i, ∑ j, (∑ t, S t i j * S t i j) / S.mass) = 1 by simp [this]
  simp only [← Finset.sum_div, ← sq]
  simp_rw [show ∀ i, (∑ j, ∑ t, S t i j ^ 2) = ∑ t, ∑ j, S t i j ^ 2 from fun _ => sum_comm]
  rw [sum_comm]
  exact div_self h.pos.ne'

/-- Partial transpose on the second factor, in the specified product basis. -/
def ptB {J : Type} (R : Matrix (I × J) (I × J) ℂ) : Matrix (I × J) (I × J) ℂ :=
  Matrix.of fun p q => R (p.1,q.2) (q.1,p.2)

/-- Partial transpose on the first factor. -/
def ptA {J : Type} (R : Matrix (I × J) (I × J) ℂ) : Matrix (I × J) (I × J) ℂ :=
  Matrix.of fun p q => R (q.1,p.2) (p.1,q.2)

theorem ptB_density {S : State I T} (h : PT S) : ptB (density S) = density S := by
  ext ⟨i,j⟩ ⟨a,b⟩
  simp only [ptB, Matrix.of_apply, density_entry, h i b a j]

theorem ptA_density {S : State I T} (h : PT S) : ptA (density S) = density S := by
  ext ⟨i,j⟩ ⟨a,b⟩
  simp only [ptA, Matrix.of_apply, density_entry, h a j i b]
  simp only [mul_comm]


/-- The *complex* trace, before taking any real part, is the embedded rational probability. -/
theorem born_identity (S : State I T) (F G : Frame I) (a : F.L) (b : G.L) :
    ((effect F a ⊗ₖ effect G b) * density S).trace = ↑(prob S F G a b) := by
  rw [density, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_cycle',
    prob, div_eq_inv_mul, Rat.cast_mul, Rat.cast_inv, Rat.cast_sum]
  apply congrArg ((S.mass : ℂ)⁻¹ * ·)
  rw [Matrix.trace]
  apply sum_congr rfl
  intro t _
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    effect_entry, amplitudes, Matrix.conjTranspose_apply, Matrix.of_apply, star_ratCast]
  simp only [amp, Rat.cast_mul, Rat.cast_sum, sq, sum_mul, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ring

end Interpretation

section Probabilities

variable [Fintype I]

open scoped MatrixOrder in
/-- Trace positivity for two effects does not require them to commute. -/
theorem trace_mul_nonneg {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  classical
  obtain ⟨D, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
  exact (hB.mul_mul_conjTranspose_same D).trace_nonneg

theorem trace_mul_real {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((A * B).trace.re : ℂ) = (A * B).trace := by
  apply Complex.ext
  · rfl
  · exact (Complex.nonneg_iff.mp (trace_mul_nonneg hA hB)).2

theorem local_sum [DecidableEq I] {A : Type} [Fintype A]
    {E : A → Matrix I I ℂ} (hE : ∑ a, E a = 1) {R : Matrix I I ℂ} (tr : R.trace = 1) :
    ∑ a, (E a * R).trace.re = 1 := by
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hE, Matrix.one_mul, tr]
  rfl

/-- Born rule for arbitrary complex local operators. -/
def born (R : Matrix (I × I) (I × I) ℂ) (E H : Matrix I I ℂ) : ℝ :=
  ((E ⊗ₖ H) * R).trace.re

theorem born_product {X Y E H : Matrix I I ℂ}
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (he : E.PosSemidef) (hh : H.PosSemidef) :
    born (X ⊗ₖ Y) E H = (E * X).trace.re * (H * Y).trace.re := by
  rw [born, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    ← trace_mul_real he hx, ← trace_mul_real hh hy, ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

theorem born_sum_right {B : Type} [Fintype B] (R : Matrix (I × I) (I × I) ℂ)
    (E : Matrix I I ℂ) (H : B → Matrix I I ℂ) :
    ∑ b, born R E (H b) = born R E (∑ b, H b) := by
  unfold born
  have he : (E ⊗ₖ (∑ b, H b)) = ∑ b, (E ⊗ₖ H b) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [Matrix.sum_apply, mul_sum]
  rw [he, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

theorem born_sum_left {A : Type} [Fintype A] (R : Matrix (I × I) (I × I) ℂ)
    (E : A → Matrix I I ℂ) (H : Matrix I I ℂ) :
    ∑ a, born R (E a) H = born R (∑ a, E a) H := by
  unfold born
  have he : ((∑ a, E a) ⊗ₖ H) = ∑ a, (E a ⊗ₖ H) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [Matrix.sum_apply, sum_mul]
  rw [he, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

end Probabilities

section Classical

variable {Q A B : Type} [Fintype Q] [Fintype A] [Fintype B]

/-- Uniform, independent questions. The payoff V is fixed for every strategy. -/
def score (V p : Q → Q → A → B → ℝ) : ℝ :=
  (∑ q, ∑ r, ∑ a, ∑ b, V q r a b * p q r a b) / (Fintype.card Q : ℝ) ^ 2

theorem score_one [Nonempty Q] {V p : Q → Q → A → B → ℝ}
    (h : ∀ q r, ∑ a, ∑ b, V q r a b * p q r a b = 1) : score V p = 1 := by
  have hc : 0 < (Fintype.card Q : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold score
  simp_rw [h]
  simp [sq, hc.ne']

theorem gap_pos [Nonempty Q] : 0 < 1 / (Fintype.card Q : ℝ) ^ 2 := by
  have hc : 0 < (Fintype.card Q : ℝ) := by exact_mod_cast Fintype.card_pos
  exact one_div_pos.mpr (pow_pos hc _)

omit [Fintype Q] [Fintype B] in
theorem pick_max [Nonempty A] (p v : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) :
    ∃ c, ∑ a, p a * v a ≤ v c := by
  obtain ⟨c, -, hc⟩ := exists_max_image univ v univ_nonempty
  refine ⟨c, ?_⟩
  calc
    _ ≤ ∑ a, p a * v c := sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hc a ha) (hp a)
    _ = v c := by rw [← sum_mul, hs, one_mul]

variable [Nonempty Q] [Nonempty A] [Nonempty B]

/-- Optimize one local question at a time, first for Alice and then for Bob. -/
theorem product_bound {V : Q → Q → A → B → ℝ}
    (det : ∀ (f : Q → A) (g : Q → B),
      ∑ q, ∑ r, V q r (f q) (g r) ≤ (Fintype.card Q : ℝ) ^ 2 - 1)
    (p : Q → A → ℝ) (s : Q → B → ℝ)
    (hp : ∀ q a, 0 ≤ p q a) (hs : ∀ r b, 0 ≤ s r b)
    (tp : ∀ q, ∑ a, p q a = 1) (ts : ∀ r, ∑ b, s r b = 1) :
    score V (fun q r a b => p q a * s r b) ≤ 1 - 1 / (Fintype.card Q : ℝ) ^ 2 := by
  choose f hf using fun q => pick_max (p q) (fun a => ∑ r, ∑ b, V q r a b * s r b) (hp q) (tp q)
  choose g hg using fun r => pick_max (s r) (fun b => ∑ q, V q r (f q) b) (hs r) (ts r)
  have hc : 0 < (Fintype.card Q : ℝ) ^ 2 := by
    exact pow_pos (by exact_mod_cast Fintype.card_pos) _
  unfold score
  rw [div_le_iff₀ hc, sub_mul, one_mul, div_mul_cancel₀ _ hc.ne']
  calc
    _ = ∑ q, ∑ a, p q a * (∑ r, ∑ b, V q r a b * s r b) := by
      apply sum_congr rfl
      intro q _
      rw [sum_comm]
      simp only [mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun r _ => sum_congr rfl fun b _ => ?_
      ring
    _ ≤ ∑ q, ∑ r, ∑ b, V q r (f q) b * s r b := sum_le_sum fun q _ => hf q
    _ = ∑ r, ∑ b, s r b * ∑ q, V q r (f q) b := by
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [sum_comm]
      simp [mul_sum, mul_comm]
    _ ≤ ∑ r, ∑ q, V q r (f q) (g r) := sum_le_sum fun r _ => hg r
    _ ≤ _ := by rw [sum_comm]; exact det f g

open MeasureTheory in
/-- Any probability space of shared seeds, allowing private randomization on each side. -/
theorem shared_bound {V : Q → Q → A → B → ℝ}
    (det : ∀ (f : Q → A) (g : Q → B),
      ∑ q, ∑ r, V q r (f q) (g r) ≤ (Fintype.card Q : ℝ) ^ 2 - 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → Q → A → ℝ) (s : Ω → Q → B → ℝ)
    (hp : ∀ z q a, 0 ≤ p z q a) (hs : ∀ z r b, 0 ≤ s z r b)
    (tp : ∀ z q, ∑ a, p z q a = 1) (ts : ∀ z r, ∑ b, s z r b = 1)
    (mp : ∀ q a, Measurable fun z => p z q a) (ms : ∀ r b, Measurable fun z => s z r b) :
    score V (fun q r a b => ∫ z, p z q a * s z r b ∂μ) ≤
      1 - 1 / (Fintype.card Q : ℝ) ^ 2 := by
  have probInt (q r : Q) (a : A) (b : B) :
      Integrable (fun z => p z q a * s z r b) μ := by
    apply (integrable_const (1 : ℝ)).mono' ((mp q a).mul (ms r b)).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro z
    change ‖p z q a * s z r b‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp z q a) (hs z r b))]
    have pa : p z q a ≤ 1 := (single_le_sum (fun x _ => hp z q x) (mem_univ a)).trans_eq (tp z q)
    have sb : s z r b ≤ 1 := (single_le_sum (fun x _ => hs z r x) (mem_univ b)).trans_eq (ts z r)
    exact (mul_le_of_le_one_left (hs z r b) pa).trans sb
  have h0 (q r : Q) (a : A) (b : B) :
      Integrable (fun z => V q r a b * (p z q a * s z r b)) μ :=
    (probInt q r a b).const_mul _
  have h1 (q r : Q) (a : A) := integrable_finsetSum univ fun b _ => h0 q r a b
  have h2 (q r : Q) := integrable_finsetSum univ fun a _ => h1 q r a
  have h3 (q : Q) := integrable_finsetSum univ fun r _ => h2 q r
  have hi : Integrable (fun z => score V (fun q r a b => p z q a * s z r b)) μ :=
    (integrable_finsetSum univ fun q _ => h3 q).div_const _
  have h := integral_mono hi (integrable_const (1 - 1 / (Fintype.card Q : ℝ) ^ 2))
    (fun z => product_bound det (p z) (s z) (hp z) (hs z) (tp z) (ts z))
  simp only [score, integral_div, integral_finsetSum univ (fun q _ => h3 q),
    fun q => integral_finsetSum univ (fun r _ => h2 q r),
    fun q r => integral_finsetSum univ (fun a _ => h1 q r a),
    fun q r a => integral_finsetSum univ (fun b _ => h0 q r a b), integral_const_mul] at h
  simpa [score] using h

end Classical

section Entanglement

variable [Fintype I] {Q A B : Type} [Fintype Q] [Fintype A] [Fintype B]

/-- Exactly the products of complex density matrices. -/
def productStates (I : Type) [Fintype I] : Set (Matrix (I × I) (I × I) ℂ) :=
  {R | ∃ X Y : Matrix I I ℂ, X.PosSemidef ∧ X.trace = 1 ∧ Y.PosSemidef ∧ Y.trace = 1 ∧ R = X ⊗ₖ Y}

/-- The uniform score is real linear in the shared operator. -/
def bell (V : Q → Q → A → B → ℝ)
    (E : Q → A → Matrix I I ℂ) (H : Q → B → Matrix I I ℂ) :
    Matrix (I × I) (I × I) ℂ →ₗ[ℝ] ℝ where
  toFun R := score V fun q r a b => born R (E q a) (H r b)
  map_add' X Y := by
    simp only [score, born, Matrix.trace_add, Complex.add_re, mul_add,
      sum_add_distrib, add_div]
  map_smul' t X := by
    simp only [score, born, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
      Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul, ← mul_div_assoc, mul_sum]
    refine congrArg (· / (Fintype.card Q : ℝ)^2) ?_
    refine sum_congr rfl fun q _ => sum_congr rfl fun r _ =>
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring

/-- A closed half-space contains all separable states, even with arbitrary local POVMs. -/
theorem separable_bound [DecidableEq I] [Nonempty Q] [Nonempty A] [Nonempty B]
    {V : Q → Q → A → B → ℝ}
    (det : ∀ (f : Q → A) (g : Q → B),
      ∑ q, ∑ r, V q r (f q) (g r) ≤ (Fintype.card Q : ℝ) ^ 2 - 1)
    {E : Q → A → Matrix I I ℂ} {H : Q → B → Matrix I I ℂ}
    (he : ∀ q a, (E q a).PosSemidef) (hh : ∀ r b, (H r b).PosSemidef)
    (te : ∀ q, ∑ a, E q a = 1) (th : ∀ r, ∑ b, H r b = 1)
    {R : Matrix (I × I) (I × I) ℂ} (sep : R ∈ closure (convexHull ℝ (productStates I))) :
    bell V E H R ≤ 1 - 1 / (Fintype.card Q : ℝ)^2 := by
  let C := {R | bell V E H R ≤ 1 - 1 / (Fintype.card Q : ℝ)^2}
  have cl : IsClosed C := isClosed_le (bell V E H).continuous_of_finiteDimensional continuous_const
  have cv : Convex ℝ C := convex_halfSpace_le (bell V E H).isLinear _
  suffices h : productStates I ⊆ C from closure_minimal (convexHull_min h cv) cl sep
  rintro _ ⟨X,Y,hx,tx,hy,ty,rfl⟩
  change score V (fun q r a b => born (X ⊗ₖ Y) (E q a) (H r b)) ≤ _
  simp_rw [fun q r a b => born_product hx hy (he q a) (hh r b)]
  exact product_bound det _ _
    (fun q a => (Complex.nonneg_iff.mp (trace_mul_nonneg (he q a) hx)).1)
    (fun r b => (Complex.nonneg_iff.mp (trace_mul_nonneg (hh r b) hy)).1)
    (fun q => local_sum (te q) tx) (fun r => local_sum (th r) ty)

end Entanglement

section Padding

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- One common finite answer type on a side. A mismatched tag has weight zero. -/
def pad (F : Q → Frame I) (q : Q) : Frame I where
  L := Σ r, (F r).L
  fin := inferInstance
  x := fun l => (F l.1).x l.2
  w := fun l => if l.1 = q then (F l.1).w l.2 else 0
  hw := by
    intro l
    split
    · exact (F l.1).hw _
    · exact le_rfl

theorem pad_gives [DecidableEq I] {F : Q → Frame I}
    (h : ∀ q, (F q).gives BoundGame.diag) (q : Q) :
    (pad F q).gives BoundGame.diag := by
  intro i j
  change ∑ l : Σ r, (F r).L, (if l.1 = q then (F l.1).w l.2 else 0) *
    ((F l.1).x l.2 i * (F l.1).x l.2 j) = _
  rw [Fintype.sum_sigma]
  rw [sum_eq_single q]
  · simpa using h q i j
  · intro r _ hr
    simp [hr]
  · simp

theorem pad_pick [DecidableEq I] [Nonempty I] {F : Q → Frame I}
    (h : ∀ q, (F q).gives BoundGame.diag) (q : Q) (a : (pad F q).L) :
    ∃ c : (F q).L, (pad F q).w a = 0 ∨
      (pad F q).w a = (F q).w c ∧ (pad F q).x a = (F q).x c := by
  obtain ⟨r,b⟩ := a
  by_cases e : r = q
  · subst r
    exact ⟨b, .inr ⟨ite_eq_left rfl, rfl⟩⟩
  · obtain ⟨c⟩ := labels_nonempty (h q)
    exact ⟨c, .inl (ite_eq_right e)⟩

theorem pad_bound [DecidableEq I] [Nonempty I] [Fintype I] [Fintype T]
    {F G : Q → Frame I} {S : State I T}
    (hF : ∀ q, (F q).gives BoundGame.diag) (hG : ∀ r, (G r).gives BoundGame.diag)
    (det : ∀ (a : ∀ q, (F q).L) (b : ∀ r, (G r).L),
      ∑ q, ∑ r, win S (F q) (G r) (a q) (b r) ≤ (Fintype.card Q : ℚ)^2 - 1)
    (f : Q → Σ q, (F q).L) (g : Q → Σ r, (G r).L) :
    ∑ q, ∑ r, win S (pad F q) (pad G r) (f q) (g r) ≤ (Fintype.card Q : ℚ)^2 - 1 := by
  choose a ha using fun q => pad_pick hF q (f q)
  choose b hb using fun r => pad_pick hG r (g r)
  refine le_trans (sum_le_sum fun q _ => sum_le_sum fun r _ => ?_) (det a b)
  have hw : 0 ≤ win S (F q) (G r) (a q) (b r) := by unfold win; split <;> norm_num
  rcases ha q with h | ⟨wa,xa⟩
  · simpa [win, prob, h] using hw
  rcases hb r with h | ⟨wb,xb⟩
  · simpa [win, prob, h] using hw
  simp only [win, prob, wa, wb, xa, xb]
  exact le_rfl

end Padding

section TensorPowers

variable [Fintype I] [Fintype T]
variable (K : Type) [DecidableEq K] [Fintype K]

theorem mass_blocks (S : State I T) : (blocks K S).mass = ∏ _ : K, S.mass := by
  unfold State.mass
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun j _ => by simp [blocks, tenM, prod_pow]

/-- Party regrouping in coordinates, with the exact normalization on both sides. -/
theorem density_blocks (S : State I T) (i j a b : K → I) :
    density (blocks K S) (i,j) (a,b) = ∏ k, density S (i k,j k) (a k,b k) := by
  simp only [density_entry, ← Rat.cast_prod, prod_div_distrib, mass_blocks]
  rw [Fintype.prod_sum]
  simp only [blocks, tenM, prod_mul_distrib]

/-- The normalized kernel products in the Bennett et al. Tiles example, in entries. -/
def tileProjector (k : Tiles.J) (i j a b : Tiles.D) : ℚ :=
  (Tiles.u k i * Tiles.v k j * (Tiles.u k a * Tiles.v k b)) / (if k = 4 then 9 else 2)

theorem tiles_mass : Tiles.S.mass = 288 := by
  simp only [State.mass, Fin.sum_univ_four, Fin.sum_univ_three]
  decide +kernel

theorem tiles_entries : ∀ i j a b : Tiles.D,
    (∑ t, Tiles.S t i j * Tiles.S t a b) =
      72 * ((if i = a ∧ j = b then 1 else 0) - ∑ k, tileProjector k i j a b) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_five]
  decide +kernel

theorem tiles_density (i j a b : Tiles.D) :
    density Tiles.S (i,j) (a,b) =
      ↑(((if i = a ∧ j = b then 1 else 0) - ∑ k, tileProjector k i j a b) / 4) := by
  rw [density_entry, tiles_mass, tiles_entries]
  congr 1
  ring

theorem tiles_power_entries (n : ℕ) (i j a b : Fin n → Cell → Tiles.D) :
    density (tilesPower n) (i,j) (a,b) =
    ∏ k, ∏ c, density Tiles.S (i k c,j k c) (a k c,b k c) := by
  simp only [tilesPower, density_blocks]

end TensorPowers

section Operational

open MeasureTheory

variable [Fintype I] [DecidableEq I]

/-- A precise finite-strategy conclusion. E and H take only their own question.
The predicate V is fixed before quantifying over classical responses.
All sums and the score use common, inhabited finite answer sets. -/
def GameOn (R : Matrix (I × I) (I × I) ℂ) (Q : Type) [Fintype Q] : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B)
    (_ : Nonempty Q) (_ : Nonempty A) (_ : Nonempty B)
    (V : Q → Q → A → B → ℝ) (E : Q → A → Matrix I I ℂ) (H : Q → B → Matrix I I ℂ),
    (∀ q r a b, V q r a b = 0 ∨ V q r a b = 1) ∧
    (∀ q a, (E q a).PosSemidef) ∧ (∀ r b, (H r b).PosSemidef) ∧
    (∀ q, ∑ a, E q a = 1) ∧ (∀ r, ∑ b, H r b = 1) ∧
    (∀ q a, ∃ (w : ℚ) (x : I → ℚ), 0 ≤ w ∧ ∀ i j, E q a i j = ↑(w * (x i * x j))) ∧
    (∀ r b, ∃ (w : ℚ) (x : I → ℚ), 0 ≤ w ∧ ∀ i j, H r b i j = ↑(w * (x i * x j))) ∧
    (∀ q r a b, 0 ≤ born R (E q a) (H r b)) ∧
    (∀ q r a b, ∃ z : ℚ, ((E q a ⊗ₖ H r b) * R).trace = ↑z) ∧
    (∀ q r, ∑ a, ∑ b, born R (E q a) (H r b) = 1) ∧
    (∀ q r a b, V q r a b = 1 ↔ 0 < born R (E q a) (H r b)) ∧
    (∀ q r r' a, ∑ b, born R (E q a) (H r b) = ∑ b, born R (E q a) (H r' b)) ∧
    (∀ q q' r b, ∑ a, born R (E q a) (H r b) = ∑ a, born R (E q' a) (H r b)) ∧
    (∀ q r, (∑ a, ∑ b, V q r a b * born R (E q a) (H r b)) = 1) ∧
    score V (fun q r a b => born R (E q a) (H r b)) = 1 ∧
    (∀ (f : Q → A) (g : Q → B),
      ∑ q, ∑ r, V q r (f q) (g r) ≤ (Fintype.card Q : ℝ)^2 - 1) ∧
    0 < 1 / (Fintype.card Q : ℝ)^2 ∧
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (p : Ω → Q → A → ℝ) (s : Ω → Q → B → ℝ),
      (∀ z q a, 0 ≤ p z q a) → (∀ z r b, 0 ≤ s z r b) →
      (∀ z q, ∑ a, p z q a = 1) → (∀ z r, ∑ b, s z r b = 1) →
      (∀ q a, Measurable fun z => p z q a) → (∀ r b, Measurable fun z => s z r b) →
      score V (fun q r a b => ∫ z, p z q a * s z r b ∂μ) ≤
        1 - 1 / (Fintype.card Q : ℝ)^2

def HasPerfectGame (R : Matrix (I × I) (I × I) ℂ) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q), GameOn R Q

theorem HasPerfectGame.entangled {R : Matrix (I × I) (I × I) ℂ} (game : HasPerfectGame R) :
    R ∉ closure (convexHull ℝ (productStates I)) := by
  rintro sep
  obtain ⟨Q,fq,A,B,fa,fb,nq,na,nb,V,E,H,-,he,hh,te,th,-,-,-,-,-,-,-,-,-,h,det,gap,-⟩ := game
  have hl := separable_bound det he hh te th sep
  change bell V E H R = 1 at h
  rw [h] at hl
  exact (sub_lt_self (1 : ℝ) gap).not_ge hl

variable [Fintype T]

omit [DecidableEq I] in
theorem prob_real (S : State I T) (F G : Frame I) (a : F.L) (b : G.L) :
    born (density S) (effect F a) (effect G b) = ↑(prob S F G a b) := by
  rw [born, born_identity, Complex.ratCast_re]

omit [DecidableEq I] in
theorem accept_iff {S : State I T} (h : Alive S) (F G : Frame I) (a : F.L) (b : G.L) :
    (win S F G a b : ℝ) = 1 ↔ 0 < born (density S) (effect F a) (effect G b) := by
  rw [prob_real, win]
  split
  · next he => simp [he]
  · next he =>
      have hp := lt_of_le_of_ne (born_nn h F G a b) (Ne.symm he)
      simp only [Rat.cast_one, true_iff]
      exact_mod_cast hp

theorem of_frames {S : State I T} (h : Alive S) {Q : Type} [Fintype Q] [nq : Nonempty Q]
    {F G : Q → Frame I}
    (hF : ∀ q, (F q).gives BoundGame.diag) (hG : ∀ r, (G r).gives BoundGame.diag)
    (det : ∀ (a : ∀ q, (F q).L) (b : ∀ r, (G r).L),
      ∑ q, ∑ r, win S (F q) (G r) (a q) (b r) ≤ (Fintype.card Q : ℚ)^2 - 1) :
    GameOn (density S) Q := by
  classical
  have : Nonempty I := by obtain ⟨_,i,_,_⟩ := h; exact ⟨i⟩
  let A := Σ q, (F q).L
  let B := Σ r, (G r).L
  let E : Q → A → Matrix I I ℂ := fun q => effect (pad F q)
  let H : Q → B → Matrix I I ℂ := fun r => effect (pad G r)
  let V : Q → Q → A → B → ℝ := fun q r a b => ↑(win S (pad F q) (pad G r) a b)
  have hf := pad_gives hF
  have hg := pad_gives hG
  have : Nonempty A := labels_nonempty (hf (Classical.choice nq))
  have : Nonempty B := labels_nonempty (hg (Classical.choice nq))
  have te : ∀ q, ∑ a, E q a = 1 := fun q => effect_sum (hf q)
  have th : ∀ r, ∑ b, H r b = 1 := fun r => effect_sum (hg r)
  have hd : ∀ (f : Q → A) (g : Q → B),
      ∑ q, ∑ r, V q r (f q) (g r) ≤ (Fintype.card Q : ℝ)^2 - 1 := by
    intro f g
    unfold V
    exact_mod_cast pad_bound hF hG det f g
  have hp (q r) (a : A) (b : B) : born (density S) (E q a) (H r b) =
      ↑(prob S (pad F q) (pad G r) a b) := prob_real _ _ _ _ _
  have hw : ∀ q r, (∑ a, ∑ b, V q r a b * born (density S) (E q a) (H r b)) = 1 := by
    intro q r
    simp only [V, hp]
    exact_mod_cast perfect_score h _ _ (hf q) (hg r)
  refine ⟨A,B,inferInstance,inferInstance,nq,inferInstance,inferInstance,V,E,H,?_,
    fun q a => effect_psd _ _, fun r b => effect_psd _ _, te, th, ?_, ?_, ?_, ?_, ?_,
    fun q r a b => accept_iff h _ _ _ _, ?_, ?_, hw, score_one hw, hd, gap_pos,
    fun _ _ μ _ p s => shared_bound hd μ p s⟩
  · intro q r a b
    unfold V win
    split <;> simp
  · intro q a
    exact ⟨_,_,(pad F q).hw a,effect_entry (pad F q) a⟩
  · intro r b
    exact ⟨_,_,(pad G r).hw b,effect_entry (pad G r) b⟩
  · intro q r a b
    simp only [hp]
    exact_mod_cast born_nn h (pad F q) (pad G r) a b
  · intro q r a b
    exact ⟨_, born_identity _ _ _ _ _⟩
  · intro q r
    simp_rw [born_sum_right, th r, born_sum_left, te q]
    rw [born, Matrix.one_kronecker_one, Matrix.one_mul, density_trace h, Complex.one_re]
  · intro q r r' a
    rw [born_sum_right, born_sum_right, th, th]
  · intro q q' r b
    rw [born_sum_left, born_sum_left, te, te]

/-- Lift the inherited rational statement, with no assumption on its witness
beyond nonzero mass and the actual quantified conditions in Perfect. -/
theorem of_perfect {S : State I T} (h : Alive S) (perfect : Perfect S) :
    HasPerfectGame (density S) := by
  obtain ⟨Q,fq,nq,F,G,hF,hG,-,-,-,det⟩ := perfect
  exact ⟨Q,fq,of_frames h hF hG det⟩

end Operational

section Theorems

/-- A one-dimensional local space cannot yield the claimed separation. -/
theorem singleton_product [Fintype I] [DecidableEq I] [Subsingleton I] [Nonempty I]
    {R : Matrix (I × I) (I × I) ℂ} (tr : R.trace = 1) :
    R ∈ closure (convexHull ℝ (productStates I)) := by
  let o := Classical.choice ‹Nonempty I›
  have he : R (o,o) (o,o) = 1 := by
    rw [Matrix.trace, sum_eq_single (o,o)] at tr
    · exact tr
    · intro p _ ne
      exact (ne (Subsingleton.elim _ _)).elim
    · simp
  have ht : (1 : Matrix I I ℂ).trace = 1 := by
    simp [Fintype.card_eq_one_iff.mpr ⟨o, fun i => Subsingleton.elim _ _⟩]
  apply subset_closure
  apply subset_convexHull ℝ
  refine ⟨1,1, Matrix.PosSemidef.one, ht, Matrix.PosSemidef.one, ht, ?_⟩
  rw [Matrix.one_kronecker_one]
  apply Matrix.ext
  intro i j
  rw [Subsingleton.elim i (o,o), Subsingleton.elim j (o,o), he, Matrix.one_apply_eq]

theorem tiles_power_pos {n : ℕ} (game : HasPerfectGame (density (tilesPower n))) : 0 < n := by
  by_contra! hn
  have hz := Nat.eq_zero_of_le_zero hn
  subst n
  apply game.entangled
  exact singleton_product (density_trace ((Tiles.alive.blocks Cell).blocks (Fin 0)))

/-- Operational existence theorem with the concrete state and a strictly positive exponent. -/
theorem tiles_strategy :
    ∃ n : ℕ, 0 < n ∧
      (density (tilesPower n)).PosSemidef ∧ (density (tilesPower n)).trace = 1 ∧
      ptA (density (tilesPower n)) = density (tilesPower n) ∧
      ptB (density (tilesPower n)) = density (tilesPower n) ∧
      density (tilesPower n) ∉ closure (convexHull ℝ (productStates (Fin n → Cell → Tiles.D))) ∧
      HasPerfectGame (density (tilesPower n)) := by
  obtain ⟨n,h,hpt,hperf⟩ := tiles_perfect
  have g := of_perfect h hperf
  exact ⟨n,tiles_power_pos g, density_psd h, density_trace h, ptA_density hpt, ptB_density hpt,
    g.entangled, g⟩

/-- The abstract rational certificate also gives a game with complex operators. -/
theorem exists_ppt_strategy :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I)
      (R : Matrix (I × I) (I × I) ℂ),
      R.PosSemidef ∧ R.trace = 1 ∧ ptA R = R ∧ ptB R = R ∧
      (ptA R).PosSemidef ∧ (ptB R).PosSemidef ∧
      R ∉ closure (convexHull ℝ (productStates I)) ∧ HasPerfectGame R := by
  obtain ⟨I,T,fi,ft,di,S,h,pt,hp⟩ := exists_ppt_perfect
  have g := of_perfect h hp
  obtain ⟨_,i,_,_⟩ := id h
  exact ⟨I,fi,di,⟨i⟩,density S,density_psd h,density_trace h,ptA_density pt,ptB_density pt,
    by rw [ptA_density pt]; exact density_psd h,
    by rw [ptB_density pt]; exact density_psd h, g.entangled, g⟩

end Theorems

section Distillation

/-- A single product Kraus operator, with rectangular local maps. -/
theorem ptB_filter {J U W : Type} [Fintype I] [Fintype J]
    (R : Matrix (I × J) (I × J) ℂ) (A : Matrix U I ℂ) (B : Matrix W J ℂ) :
    ptB ((A ⊗ₖ B) * R * (A ⊗ₖ B)ᴴ) =
      (A ⊗ₖ B.map star) * ptB R * (A ⊗ₖ B.map star)ᴴ := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨a,b⟩
  simp only [ptB, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.conjTranspose_apply, Matrix.map_apply, star_mul, star_star, sum_mul]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

/-- The output need be neither trace preserving nor normalized. This covers selected branches. -/
theorem ptB_separable_map {J U W L : Type} [Fintype I] [Fintype J] [Fintype L]
    [Finite U] [Finite W] {R : Matrix (I × J) (I × J) ℂ} (h : (ptB R).PosSemidef)
    (A : L → Matrix U I ℂ) (B : L → Matrix W J ℂ) :
    (ptB (∑ l, (A l ⊗ₖ B l) * R * (A l ⊗ₖ B l)ᴴ)).PosSemidef := by
  have he : ptB (∑ l, (A l ⊗ₖ B l) * R * (A l ⊗ₖ B l)ᴴ) =
      ∑ l, ptB ((A l ⊗ₖ B l) * R * (A l ⊗ₖ B l)ᴴ) := by
    apply Matrix.ext
    intro p q
    simp [ptB, Matrix.sum_apply]
  rw [he]
  apply Matrix.posSemidef_sum
  intro l _
  rw [ptB_filter]
  exact h.mul_mul_conjTranspose_same _

abbrev Bit := Fin 2

/-- Projector onto (|01⟩ - |10⟩)/√2. -/
def singlet : Matrix (Bit × Bit) (Bit × Bit) ℂ :=
  let v : Bit × Bit → ℂ := fun p => if p.1 = p.2 then 0 else if p.1 = 0 then 1 else -1
  (1/2 : ℂ) • Matrix.vecMulVec v (star v)

/-- The singlet witness is the partial transpose of a positive rank-one operator. -/
theorem ppt_singlet_bound {R : Matrix (Bit × Bit) (Bit × Bit) ℂ} (h : (ptB R).PosSemidef) :
    (singlet * R).trace.re ≤ R.trace.re / 2 := by
  let v : Bit × Bit → ℂ := fun p => if p.1 = p.2 then 1 else 0
  have he : (Matrix.vecMulVec v (star v) * ptB R).trace =
      R.trace - 2 * (singlet * R).trace := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.vecMulVec, Fintype.sum_prod_type,
      Fin.sum_univ_two, ptB, singlet, v]
    ring
  have hp := (Complex.nonneg_iff.mp
    (trace_mul_nonneg (Matrix.posSemidef_vecMulVec_self_star v) h)).1
  rw [he, Complex.sub_re] at hp
  simp at hp
  linarith

end Distillation

section BoundEntanglement

variable [Fintype I] [Fintype T]

/-- All two-qubit outputs from arbitrary finite powers and finite sums of product Kraus maps.
No trace constraint is imposed. This includes all normalized successful branches by scaling. -/
def filtered (S : State I T) : Set (Matrix (Bit × Bit) (Bit × Bit) ℂ) :=
  {R | ∃ (m k : ℕ) (A B : Fin k → Matrix Bit (Fin m → I) ℂ),
    R = ∑ l, (A l ⊗ₖ B l) * density (blocks (Fin m) S) * (A l ⊗ₖ B l)ᴴ}

/-- Single uniform inequality even for limits with unbounded copy and branch counts. -/
theorem filtered_bound {S : State I T} (h : Alive S) (pt : PT S)
    {R : Matrix (Bit × Bit) (Bit × Bit) ℂ} (hr : R ∈ closure (filtered S)) :
    (singlet * R).trace.re ≤ R.trace.re / 2 := by
  have cl : IsClosed {R : Matrix (Bit × Bit) (Bit × Bit) ℂ |
      (singlet * R).trace.re ≤ R.trace.re / 2} := by
    apply isClosed_le <;> simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] <;> fun_prop
  refine closure_minimal ?_ cl hr
  rintro _ ⟨m,k,A,B,rfl⟩
  apply ppt_singlet_bound
  apply ptB_separable_map
  rw [ptB_density (pt.blocks (Fin m))]
  exact density_psd (h.blocks (Fin m))

theorem success_fidelity {S : State I T} (h : Alive S) (pt : PT S)
    {R : Matrix (Bit × Bit) (Bit × Bit) ℂ} (hr : R ∈ closure (filtered S))
    (positive : 0 < R.trace.re) : (singlet * R).trace.re / R.trace.re ≤ 1/2 := by
  rw [div_le_iff₀ positive]
  linarith [filtered_bound h pt hr]

theorem singlet_checks : singlet.PosSemidef ∧ singlet.trace = 1 ∧ singlet * singlet = singlet := by
  refine ⟨?_, ?_, ?_⟩
  · apply (Matrix.posSemidef_vecMulVec_self_star _).smul
    norm_num [Complex.nonneg_iff]
  · norm_num [singlet, Matrix.trace, Matrix.vecMulVec, Fintype.sum_prod_type, Fin.sum_univ_two]
  · apply Matrix.ext
    rintro ⟨i,j⟩ ⟨a,b⟩
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      norm_num [singlet, Matrix.mul_apply, Matrix.vecMulVec, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem no_singlet {S : State I T} (h : Alive S) (pt : PT S) :
    singlet ∉ closure (filtered S) := by
  intro hr
  have hb := filtered_bound h pt hr
  rw [singlet_checks.2.2, singlet_checks.2.1, Complex.one_re] at hb
  norm_num at hb

/-- A single finite, fixed state supports the game and the distillation obstruction. -/
theorem perfect_bound_entanglement :
    ∃ n : ℕ, 0 < n ∧
      (density (tilesPower n)).PosSemidef ∧ (density (tilesPower n)).trace = 1 ∧
      ptA (density (tilesPower n)) = density (tilesPower n) ∧
      ptB (density (tilesPower n)) = density (tilesPower n) ∧
      density (tilesPower n) ∉ closure (convexHull ℝ (productStates (Fin n → Cell → Tiles.D))) ∧
      HasPerfectGame (density (tilesPower n)) ∧
      singlet ∉ closure (filtered (tilesPower n)) ∧
      ∀ R ∈ closure (filtered (tilesPower n)), 0 < R.trace.re →
        (singlet * R).trace.re / R.trace.re ≤ 1/2 := by
  obtain ⟨n,hn,hρ,tr,ha,hb,ent,g⟩ := tiles_strategy
  have h : Alive (tilesPower n) := (Tiles.alive.blocks Cell).blocks (Fin n)
  have pt : PT (tilesPower n) := (Tiles.pt.blocks Cell).blocks (Fin n)
  exact ⟨n,hn,hρ,tr,ha,hb,ent,g,no_singlet h pt,fun _ hr => success_fidelity h pt hr⟩

end BoundEntanglement

/-! ## A quantitative Tiles proof via square dual frames

The existence proof above does not depend on this section. Here the number
of copies will come from a uniform matrix bound, without choice of a
minimum gain over all colorings.
-/
namespace Quantitative

open scoped MatrixOrder

section Rational

/-- View inherited rational arrays in the ordinary real matrix order. -/
def realM (A : M I) : Matrix I I ℝ := Matrix.of fun i j => ↑(A i j)

theorem realM_injective : Function.Injective (realM (I := I)) := by
  intro A B h
  funext i j
  have e : (A i j : ℝ) = (B i j : ℝ) := congrArg (fun N => N i j) h
  exact_mod_cast e

theorem realM_diag [DecidableEq I] : realM (BoundGame.diag : M I) = 1 := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;> simp [realM, BoundGame.diag, Matrix.one_apply, h]

theorem realM_add (A B : M I) : realM (A + B) = realM A + realM B := by
  ext i j
  simp [realM]

theorem realM_sub (A B : M I) : realM (A - B) = realM A - realM B := by
  ext i j
  simp [realM]

theorem realM_smul (c : ℚ) (A : M I) : realM (c • A) = (c : ℝ) • realM A := by
  ext i j
  simp [realM]

theorem realM_zero : realM (0 : M I) = 0 := by
  ext i j
  simp [realM]

theorem cone_psd [Fintype I] {P : V I → Prop} {A : M I} (h : Cone P A) :
    (realM A).PosSemidef := by
  induction h with
  | zero => rw [realM_zero]; exact .zero
  | gen x _ =>
    have e : realM (ket x) =
        Matrix.vecMulVec (fun i => (x i : ℝ)) (star fun i => (x i : ℝ)) := by
      ext i j
      simp [realM, ket, Matrix.vecMulVec]
    rw [e]
    exact Matrix.posSemidef_vecMulVec_self_star _
  | add _ _ h1 h2 => rw [realM_add]; exact h1.add h2
  | scale c hc _ h => rw [realM_smul]; exact h.smul (by exact_mod_cast hc)

/-- One exact rational rank-one subtraction. Division by zero gives zero. -/
def peel (A : M I) (k : I) : M I :=
  A - (A k k)⁻¹ • ket (A k)

theorem peel_add {A : M I} {k : I} (hk : 0 ≤ A k k) (hr : Positive (peel A k)) :
    Positive A := by
  have h : Positive ((A k k)⁻¹ • ket (A k)) :=
    .scale _ (inv_nonneg.mpr hk) (.gen _ trivial)
  simpa only [peel, sub_add_cancel] using hr.add h

theorem peel_psd [Fintype I] {A : M I} (h : (realM A).PosSemidef) (k : I) :
    (realM (peel A k)).PosSemidef := by
  classical
  let X := realM A
  have sym (i j : I) : X j i = X i j := by
    simpa using h.isHermitian.apply i j
  let U : Matrix I I ℝ := Matrix.of fun i j =>
    (if i = j then 1 else 0) - if j = k then (X k k)⁻¹ * X k i else 0
  have eq : realM (peel A k) = U * X * Uᴴ := by
    have ex (i j : I) : (U * X) i j = X i j - (X k k)⁻¹ * X k i * X k j := by
      simp [U, Matrix.mul_apply, sub_mul, ite_mul, sum_sub_distrib]
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    simp only [ex, Matrix.conjTranspose_apply, star_trivial]
    have u (l : I) : U j l = (if j = l then 1 else 0) -
        if l = k then (X k k)⁻¹ * X k j else 0 := rfl
    have e0 : realM (peel A k) i j = X i j - (X k k)⁻¹ * (X k i * X k j) := by
      simp [peel, realM, ket, X]
    rw [e0]
    simp only [u, mul_sub, mul_ite, mul_zero, mul_one, sum_sub_distrib,
      sum_ite_eq, sum_ite_eq', mem_univ, ↓reduceIte]
    rw [sym k i]
    by_cases hk : X k k = 0
    · simp [hk]
    · field_simp
      ring
  rw [eq]
  exact h.mul_mul_conjTranspose_same _

/-- Rational PSD matrices admit finite rational rank-one resolutions with
nonnegative rational weights, including when singular. -/
theorem psd_cone [Fintype I] {A : M I} (h : (realM A).PosSemidef) :
    Positive A := by
  classical
  suffices step : ∀ s : Finset I, ∀ B : M I, (realM B).PosSemidef →
      (∀ i ∉ s, B i i = 0) → Positive B from
    step univ A h (fun _ hi => (hi (mem_univ _)).elim)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro B hb hz
    have tr : (realM B).trace = 0 := by simp [Matrix.trace, realM, hz]
    have he := realM_injective ((hb.trace_eq_zero_iff.mp tr).trans realM_zero.symm)
    rw [he]
    exact .zero
  | @insert k s _ ih =>
    intro B hb hz
    have hnn (C : M I) (hc : (realM C).PosSemidef) (i : I) : 0 ≤ C i i := by
      have h' : 0 ≤ (C i i : ℝ) := hc.diag_nonneg (i := i)
      exact_mod_cast h'
    have hk := hnn B hb k
    have hr := peel_psd hb k
    apply peel_add hk
    apply ih _ hr
    intro i hi
    apply le_antisymm _ (hnn _ hr i)
    by_cases e : i = k
    · subst i
      by_cases z : B k k = 0
      · simp [peel, z]
      · simp [peel, ket, ← mul_assoc, inv_mul_cancel₀ z]
    · have z := hz i (by simp [e, hi])
      change B i i - (B k k)⁻¹ * (B k i * B k i) ≤ 0
      rw [z]
      exact sub_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hk) (mul_self_nonneg _))

end Rational

section Dual

/-- Two square lists of rational columns. The weights are used reciprocally. -/
structure Twins (I : Type) where
  x : I → V I
  y : I → V I
  w : I → ℚ

def gram [Fintype I] (w : I → ℚ) (x : I → V I) : M I :=
  fun i j => ∑ r, w r * (x r i * x r j)

def col (x : I → V I) : Matrix I I ℝ := Matrix.of fun i r => (x r i : ℝ)

variable [Fintype I] [DecidableEq I]

theorem gram_matrix (w : I → ℚ) (x : I → V I) :
    realM (gram w x) = col x * Matrix.diagonal (fun r => (w r : ℝ)) * (col x)ᵀ := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, realM, gram, col,
    Matrix.of_apply, Rat.cast_sum, Rat.cast_mul]
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq I] in
theorem gram_cone {P : V I → Prop} {w : I → ℚ} {x : I → V I}
    (hw : ∀ r, 0 ≤ w r) (hx : ∀ r, P (x r)) : Cone P (gram w x) :=
  Frame.cone ⟨I, inferInstance, x, w, hw⟩ (fun _ _ => rfl) hx

def Twins.F (D : Twins I) := realM (gram D.w D.x)
def Twins.G (D : Twins I) := realM (gram (fun i => (D.w i)⁻¹) D.y)

def Dual (D : Twins I) : Prop :=
  (∀ r, 0 < D.w r) ∧ ∀ i j, (∑ r, D.x r i * D.y r j) = BoundGame.diag i j

def Bounded (D : Twins I) (a b : ℝ) : Prop :=
  Dual D ∧ D.F ≤ a • (1 : Matrix I I ℝ) ∧ D.G ≤ b • (1 : Matrix I I ℝ)

theorem Dual.FG {D : Twins I} (hd : Dual D) : D.F * D.G = 1 := by
  have xy : col D.x * (col D.y)ᵀ = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    simp only [col, Matrix.of_apply, Matrix.transpose_apply, ← Rat.cast_mul,
      ← Rat.cast_sum, hd.2, BoundGame.diag, Matrix.one_apply]
    split <;> simp
  have yx : (col D.x)ᵀ * col D.y = 1 := by
    have t := congrArg Matrix.transpose (mul_eq_one_comm.mp xy)
    simpa using t
  let W := Matrix.diagonal fun i => (D.w i : ℝ)
  let Z := Matrix.diagonal fun i => ((D.w i)⁻¹ : ℝ)
  have wz : W * Z = 1 := by
    unfold W Z
    rw [Matrix.diagonal_mul_diagonal]
    have e : ∀ i, (D.w i : ℝ) * ((D.w i)⁻¹ : ℝ) = 1 :=
      fun i => mul_inv_cancel₀ (by exact_mod_cast (hd.1 i).ne')
    simp [e]
  rw [Twins.F, Twins.G, gram_matrix, gram_matrix]
  simp only [Rat.cast_inv]
  change col D.x * W * (col D.x)ᵀ * (col D.y * Z * (col D.y)ᵀ) = 1
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (col D.x)ᵀ, yx, Matrix.mul_one,
    Matrix.mul_assoc _ W, wz, Matrix.mul_one, xy]

theorem Dual.psd {D : Twins I} (hd : Dual D) : D.F.PosSemidef ∧ D.G.PosSemidef := by
  exact ⟨cone_psd (gram_cone (P := fun _ => True) (fun r => (hd.1 r).le) (fun _ => trivial)),
    cone_psd (gram_cone (P := fun _ => True) (fun r => inv_nonneg.mpr (hd.1 r).le)
      (fun _ => trivial))⟩

end Dual

section Bounds

/-- The largest possible upper endpoint of a normalized Tiles triple. -/
def alpha : ℝ := 1 + Real.sqrt 30 / 6

/-- Common bound for each of the two depth-four frame operators. -/
def cap : ℝ := 241 + 44 * Real.sqrt 30

theorem root30_sq : Real.sqrt 30 ^ 2 = 30 := Real.sq_sqrt (by norm_num)

theorem alpha_pos : 0 < alpha := by unfold alpha; positivity

theorem cap_pos : 0 < cap := by unfold cap; positivity

theorem cap_eq : 36 * alpha ^ 4 = cap := by
  unfold cap alpha
  have h := root30_sq
  linear_combination (Real.sqrt 30 ^ 2 / 36 + 2 * Real.sqrt 30 / 3 + 41 / 6) * h

variable [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem unscale_psd {c : ℝ} (hc : 0 < c) {X : Matrix I I ℝ} (h : (c • X).PosSemidef) :
    X.PosSemidef := by
  simpa only [inv_smul_smul₀ hc.ne'] using h.smul (inv_nonneg.mpr hc.le)

/-- Complete a matrix square using the inverse relation. This needs no
numerical approximation to the triple's extremal eigenvalues. -/
theorem local_bound {X Y : Matrix I I ℝ} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (xy : X * Y = 1) {a b : ℝ} (hb : 0 ≤ b) (hab : a * b = 6)
    (h : a • X + b • Y ≤ (12 : ℝ) • (1 : Matrix I I ℝ)) :
    X ≤ (b * alpha) • (1 : Matrix I I ℝ) := by
  let t := 6 - Real.sqrt 30
  have hc : 0 < 6 - t ^ 2 := by
    unfold t
    have h' : 5 < Real.sqrt 30 := by nlinarith [root30_sq, Real.sqrt_nonneg 30]
    nlinarith [root30_sq]
  have he : (6 - t^2) * alpha = 12 - 2*t := by
    unfold alpha t
    linear_combination (1 - Real.sqrt 30 / 6) * root30_sq
  have yx := mul_eq_one_comm.mp xy
  let U := t • X - b • (1 : Matrix I I ℝ)
  have u : Uᴴ = U := by
    simp only [U, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_one, hx.isHermitian.eq]
  have hp := ((Matrix.le_iff.mp h).smul hb).add (hy.mul_mul_conjTranspose_same U)
  rw [u] at hp
  apply Matrix.le_iff.mpr
  apply unscale_psd hc
  have eq :
      b • ((12 : ℝ) • (1 : Matrix I I ℝ) - (a • X + b • Y)) + U * Y * U =
        (6 - t^2) • ((b * alpha) • (1 : Matrix I I ℝ) - X) := by
    simp only [U, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, xy, yx, smul_sub, smul_add, smul_smul]
    rw [show b * a = 6 by rw [mul_comm,hab], ← sub_mul (6 : ℝ) (t^2),
      show (6-t^2) * (b * alpha) = b * (12 - 2*t) by rw [mul_left_comm, he]]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rwa [← eq]

/-- A sharp bound from the product of the two commuting PSD residuals. -/
theorem reciprocal_bound {X Y : Matrix I I ℝ}
    (xy : X * Y = 1) (hx : X ≤ cap • (1 : Matrix I I ℝ)) (hy : Y ≤ cap • (1 : Matrix I I ℝ)) :
    X + Y ≤ (482 : ℝ) • (1 : Matrix I I ℝ) := by
  have yx := mul_eq_one_comm.mp xy
  have he : cap ^ 2 + 1 = 482 * cap := by
    unfold cap
    linear_combination 1936 * root30_sq
  have expand (U V : Matrix I I ℝ) (e : U * V = 1) :
      (cap • (1 : Matrix I I ℝ) - U) * (cap • (1 : Matrix I I ℝ) - V) =
        cap • ((482 : ℝ) • (1 : Matrix I I ℝ) - (U + V)) := by
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      e, smul_sub, smul_add, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (1 : Matrix I I ℝ) i j * he
  have comm : Commute (cap • (1 : Matrix I I ℝ) - X) (cap • (1 : Matrix I I ℝ) - Y) := by
    rw [commute_iff_eq, expand X Y xy, expand Y X yx, add_comm X Y]
  have h := Commute.mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy) comm
  rw [expand X Y xy] at h
  exact Matrix.le_iff.mpr (unscale_psd cap_pos (Matrix.nonneg_iff_posSemidef.mp h))

end Bounds

section Polarization

variable [Fintype I] [DecidableEq I]

def polarized (D : Twins I) (t : ℚ) : M I :=
  gram (fun r => D.w r / 4) (fun r => D.x r + (t / D.w r) • D.y r)

omit [DecidableEq I] in
theorem polarized_cone {D : Twins I} (hw : ∀ i, 0 < D.w i) {P : V I → Prop}
    (hp : ∀ r (a b : ℚ), P (a • D.x r + b • D.y r)) (t : ℚ) :
    Cone P (polarized D t) := by
  apply gram_cone (fun r => div_nonneg (hw r).le (by norm_num))
  intro r
  simpa only [one_smul] using hp r (1 : ℚ) (t / D.w r)

theorem polarized_eq {D : Twins I} (hd : Dual D) (t : ℚ) (ht : t^2 = 1) :
    (4 : ℚ) • polarized D t =
      gram D.w D.x + gram (fun i => (D.w i)⁻¹) D.y + (2*t) • BoundGame.diag := by
  funext i j
  have e : (2*t) * BoundGame.diag i j =
      t * (∑ r, D.x r i * D.y r j) + t * (∑ r, D.x r j * D.y r i) := by
    rw [hd.2, hd.2]
    have h : BoundGame.diag j i = BoundGame.diag i j := by simp [BoundGame.diag, eq_comm]
    rw [h]
    ring
  simp only [polarized, gram, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  have hn := hd.1 r
  field_simp
  ring_nf
  rw [ht]
  ring

theorem split_at_121 {D : Twins I} (hd : Bounded D cap cap) {P : V I → Prop}
    (hp : ∀ r (a b : ℚ), P (a • D.x r + b • D.y r)) : ∃ s : Split P, s.p = 1/121 := by
  let X := polarized D 1
  let Y := polarized D (-1)
  have hx : Cone P X := polarized_cone hd.1.1 hp _
  have hy : Cone P Y := polarized_cone hd.1.1 hp _
  have ex := polarized_eq hd.1 1 (by norm_num)
  have ey := polarized_eq hd.1 (-1) (by norm_num)
  have diff : X - Y = BoundGame.diag := by
    funext i j
    have hx' := congrFun (congrFun ex i) j
    have hy' := congrFun (congrFun ey i) j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx' hy'
    change polarized D 1 i j - polarized D (-1) i j = BoundGame.diag i j
    linarith
  have ub : Positive ((121 : ℚ) • BoundGame.diag - X) := by
    apply psd_cone
    have hreal : (4 : ℝ) • realM X =
        D.F + D.G + (2 : ℝ) • (1 : Matrix I I ℝ) := by
      have e := congrArg realM ex
      rw [realM_smul, realM_add, realM_add, realM_smul, realM_diag] at e
      norm_num at e
      exact e
    have h := Matrix.le_iff.mp (reciprocal_bound hd.1.FG hd.2.1 hd.2.2)
    apply unscale_psd (c := 4) (by norm_num)
    rw [realM_sub, realM_smul, realM_diag, smul_sub, hreal]
    convert h using 1
    ext i j
    simp [Matrix.smul_apply]
    ring
  let C := (1/120 : ℚ) • Y
  let R := (1/120 : ℚ) • ((121 : ℚ) • BoundGame.diag - X)
  refine ⟨⟨C,R,1/121,by norm_num,?_,.scale _ (by norm_num) hy,.scale _ (by norm_num) ub,?_⟩,rfl⟩
  · unfold C R
    rw [← diff]
    funext i j
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  · have e : C + (1/121 : ℚ) • R = (1/121 : ℚ) • X := by
      unfold C R
      rw [← diff]
      funext i j
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [e]
    exact .scale _ (by norm_num) hx

end Polarization

section Adaptive

variable {J : Type}

/-- Tensor product with a second pair that can depend on the first branch. -/
def pairVec (x : V I) (z : V J) : V (I × J) := fun u => x u.1 * z u.2

def branch (D : Twins I) (E : I → Twins J) : Twins (I × J) where
  x r := pairVec (D.x r.1) ((E r.1).x r.2)
  y r := pairVec (D.y r.1) ((E r.1).y r.2)
  w r := D.w r.1 * (E r.1).w r.2

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem branch_dual {D : Twins I} {E : I → Twins J} (h : Dual D) (g : ∀ i, Dual (E i)) :
    Dual (branch D E) := by
  refine ⟨fun r => mul_pos (h.1 r.1) ((g r.1).1 r.2),?_⟩
  rintro ⟨i,j⟩ ⟨k,l⟩
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ r, D.x r i * D.y r k * (∑ s, (E r).x s j * (E r).y s l) := by
      refine sum_congr rfl fun r _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun s _ => mul_mul_mul_comm _ _ _ _
    _ = BoundGame.diag i k * BoundGame.diag j l := by
      simp_rw [fun r => (g r).2 j l]
      rw [← sum_mul, h.2]
    _ = _ := by
      by_cases e : i = k <;> by_cases f : j = l <;> simp [BoundGame.diag,e,f]

/-- The tensor estimate is a sum of positive residuals, with one residual for
each possible second frame. The later frames need no independence hypothesis. -/
theorem branch_gram {x : I → V I} {w : I → ℚ} {y : I → J → V J} {v : I → J → ℚ}
    {a c : ℝ} (hw : ∀ i, 0 < w i) (hc : 0 ≤ c)
    (h : realM (gram w x) ≤ a • (1 : Matrix I I ℝ))
    (g : ∀ r, realM (gram (v r) (y r)) ≤ c • (1 : Matrix J J ℝ)) :
    realM (gram (fun r : I × J => w r.1 * v r.1 r.2)
      (fun r => pairVec (x r.1) (y r.1 r.2))) ≤ (a*c) • (1 : Matrix (I × J) (I × J) ℝ) := by
  let L := fun r => realM (w r • ket (x r))
  let R := fun r => realM (gram (v r) (y r))
  have lp (r : I) : (L r).PosSemidef :=
    cone_psd (P := fun _ => True) (.scale _ (hw r).le (.gen _ trivial))
  have hp := (Matrix.le_iff.mp h).kronecker
    ((Matrix.PosSemidef.one (n := J) (R := ℝ)).smul hc)
  have hq : (∑ r, L r ⊗ₖ (c • (1 : Matrix J J ℝ) - R r)).PosSemidef :=
    Matrix.posSemidef_sum _ fun r _ => (lp r).kronecker (Matrix.le_iff.mp (g r))
  apply Matrix.le_iff.mpr
  convert hp.add hq using 1
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  have d : (1 : Matrix (I × J) (I × J) ℝ) (i,j) (k,l) =
      (1 : Matrix I I ℝ) i k * (1 : Matrix J J ℝ) j l := by
    rw [← Matrix.one_kronecker_one]
    rfl
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.kronecker_apply, L, R, realM, Matrix.of_apply, d, gram, pairVec, ket, Pi.smul_apply,
    smul_eq_mul, Fintype.sum_prod_type, Rat.cast_sum, Rat.cast_mul, mul_sub, sum_sub_distrib]
  simp only [← sum_mul]
  have e : (∑ r, ∑ s, (w r : ℝ) * ↑(v r s) *
      (↑(x r i) * ↑(y r s j) * (↑(x r k) * ↑(y r s l)))) =
      ∑ r, (w r : ℝ) * (↑(x r i) * ↑(x r k)) *
        ∑ s, (v r s : ℝ) * (↑(y r s j) * ↑(y r s l)) := by
    apply sum_congr rfl
    intro r _
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [e]
  ring

theorem branch_bounded {D : Twins I} {E : I → Twins J} {a b c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : Bounded D a b) (g : ∀ i, Bounded (E i) c d) :
    Bounded (branch D E) (a*c) (b*d) := by
  refine ⟨branch_dual h.1 (fun i => (g i).1), ?_, ?_⟩
  · exact branch_gram (x := D.x) (v := fun r => (E r).w) (y := fun r => (E r).x)
      h.1.1 hc h.2.1 (fun r => (g r).2.1)
  · simp only [Twins.G, branch, mul_inv]
    exact branch_gram (x := D.y) (w := fun r => (D.w r)⁻¹)
      (v := fun r i => ((E r).w i)⁻¹) (y := fun r => (E r).y)
      (fun r => inv_pos.mpr (h.1.1 r)) hd h.2.2 (fun r => (g r).2.2)

end Adaptive

section Local

open BoundGame.Tiles

/-- An exact three-pivot PSD test. The residual equality is part of the test. -/
def checked (A : M D) : Prop :=
  0 ≤ A 0 0 ∧ 0 ≤ peel A 0 1 1 ∧ 0 ≤ peel (peel A 0) 1 2 2 ∧
    ∀ i j, peel (peel (peel A 0) 1) 2 i j = 0

theorem checked_pos {A : M D} (h : checked A) : Positive A := by
  apply peel_add h.1
  apply peel_add h.2.1
  apply peel_add h.2.2.1
  have eq : peel (peel (peel A 0) 1) 2 = 0 := by
    funext i j
    exact h.2.2.2 i j
  rw [eq]
  exact .zero

/-- The dual columns are Cramer coefficients evaluated on coordinate vectors. -/
def triple (p q r : V D) : Twins D where
  x := ![p,q,r]
  y := ![fun i => det (basis i) q r / det p q r,
         fun i => det p (basis i) r / det p q r,
         fun i => det p q (basis i) / det p q r]
  w := fun i => (∑ j, (![p,q,r] i j)^2)⁻¹

def slack (T : Twins D) : M D :=
  (12 : ℚ) • BoundGame.diag -
   ((6 : ℚ) • gram T.w T.x + gram (fun i => (T.w i)⁻¹) T.y)

def family (s : Bool) := if s then v else u

set_option maxHeartbeats 2000000 in
/-- Only 20 ordered choices survive the increasing-index tests. Checked
by reduction in the kernel. -/
theorem tables : ∀ (s : Bool) (i j k : J), i < j → j < k →
    let T := triple (family s i) (family s j) (family s k)
    Dual T ∧ checked (slack T) := by
  unfold Dual checked
  decide +kernel

theorem triple_bound {T : Twins D} (h : Dual T) (hc : checked (slack T)) :
    Bounded T alpha (6*alpha) := by
  have e : (6 : ℝ) • T.F + T.G ≤ (12 : ℝ) • (1 : Matrix D D ℝ) := by
    have hp := cone_psd (checked_pos hc)
    rw [slack, realM_sub, realM_add, realM_smul, realM_smul, realM_diag] at hp
    norm_num at hp
    exact Matrix.le_iff.mpr hp
  have h1 : (6 : ℝ) • T.F + (1 : ℝ) • T.G ≤ (12 : ℝ) • (1 : Matrix D D ℝ) := by
    simpa only [one_smul] using e
  refine ⟨h,?_,?_⟩
  · simpa only [one_mul] using local_bound h.psd.1 h.psd.2 h.FG zero_le_one (by norm_num) h1
  · exact local_bound h.psd.2 h.psd.1 (mul_eq_one_comm.mp h.FG)
      (by norm_num) (a := 1) (by norm_num) (by rw [add_comm]; exact h1)

end Local

section Selection

variable {J K L : Type}

def glue (P : K → V I → V I → Prop) (R : L → V J → V J → Prop)
    (w : K × L) (x y : V (I × J)) : Prop :=
  ∃ p q r s, P w.1 p q ∧ R w.2 r s ∧ x = pairVec p r ∧ y = pairVec q s

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Each column pair is assigned to a word in the selected class. -/
def Picks (P : K → V I → V I → Prop) (c : K → Prop) (a b : ℝ) : Prop :=
  ∃ D : Twins I, Bounded D a b ∧ ∀ r, ∃ j, c j ∧ P j (D.x r) (D.y r)

def EitherSide (P R : K → V I → V I → Prop) (a b c d : ℝ) : Prop :=
  ∀ p : K → Prop, Picks P p a b ∨ Picks R (fun j => ¬ p j) c d

theorem picks_glue {P : K → V I → V I → Prop} {R : L → V J → V J → Prop}
    {a b c d : ℝ} {p : K → Prop} {q : K × L → Prop} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : Picks P p a b) (g : ∀ k, p k → Picks R (fun l => q (k,l)) c d) :
    Picks (glue P R) q (a*c) (b*d) := by
  obtain ⟨D,hD,hx⟩ := h
  choose k hk hp using hx
  choose E hE hz using fun r => g (k r) (hk r)
  refine ⟨branch D E, branch_bounded hc hd hD hE, ?_⟩
  rintro ⟨r,s⟩
  obtain ⟨l,hl,he⟩ := hz r s
  exact ⟨(k r,l),hl,_,_,_,_,hp r,he,rfl,rfl⟩

/-- Color prefixes according to the side that can be chosen on their extensions. -/
theorem either_glue {P R : K → V I → V I → Prop} {P' R' : L → V J → V J → Prop}
    {a b c d e f g h : ℝ} (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (u : EitherSide P R a b c d) (v : EitherSide P' R' e f g h) :
    EitherSide (glue P P') (glue R R') (a*e) (b*f) (c*g) (d*h) := by
  intro q
  let p := fun k => Picks P' (fun l => q (k,l)) e f
  rcases u p with h1 | h2
  · exact .inl (picks_glue he hf h1 fun _ hk => hk)
  · exact .inr (picks_glue hg hh h2 fun k hk => (v fun l => q (k,l)).resolve_left hk)

omit [Fintype J] [DecidableEq J] in
theorem swap_bounded {D : Twins I} {a b : ℝ} (h : Bounded D a b) :
    Bounded ⟨D.y,D.x,fun i => (D.w i)⁻¹⟩ b a := by
  refine ⟨⟨fun i => inv_pos.mpr (h.1.1 i),?_⟩,h.2.2,?_⟩
  · intro i j
    simpa only [mul_comm, BoundGame.diag, eq_comm] using h.1.2 j i
  · simpa only [Twins.G, Twins.F, inv_inv] using h.2.1

end Selection

section Four

open BoundGame.Tiles

def tag (b : Bool) (f : J → V D) (j : J) (x y : V D) : Prop :=
  (if b then y else x) = f j

def cost (b : Bool) : ℝ := if b then 6*alpha else alpha

theorem cost_pos (b : Bool) : 0 ≤ cost b := by
  cases b <;> simp [cost, alpha_pos.le]

theorem pick_triple (s b : Bool) (p : J → Prop) {i j k : J} (hij : i < j) (hjk : j < k)
    (hi : p i) (hj : p j) (hk : p k) :
    Picks (tag b (family s)) p (cost b) (cost (!b)) := by
  let T := triple (family s i) (family s j) (family s k)
  have ht : Bounded T alpha (6*alpha) :=
    triple_bound (tables s i j k hij hjk).1 (tables s i j k hij hjk).2
  have assigned (r : D) : ∃ l, p l ∧ T.x r = family s l := by
    fin_cases r
    · exact ⟨i,hi,rfl⟩
    · exact ⟨j,hj,rfl⟩
    · exact ⟨k,hk,rfl⟩
  cases b
  · exact ⟨T,ht,assigned⟩
  · exact ⟨_,swap_bounded ht,assigned⟩

theorem slot (b d : Bool) :
    EitherSide (tag b u) (tag d v) (cost b) (cost (!b)) (cost d) (cost (!d)) := by
  classical
  intro p
  let t := fun j => decide (p j)
  have e : ![t 0,t 1,t 2,t 3,t 4] = t := by funext j; fin_cases j <;> rfl
  obtain ⟨i,j,k,hij,hjk,h₁,h₂⟩ := five (t 0) (t 1) (t 2) (t 3) (t 4)
  rw [e] at h₁ h₂
  cases h : t k with
  | true =>
    exact .inl (pick_triple false b p hij hjk (of_decide_eq_true (h₁.trans (h₂.trans h)))
      (of_decide_eq_true (h₂.trans h)) (of_decide_eq_true h))
  | false =>
    exact .inr (pick_triple true d (fun j => ¬ p j) hij hjk
      (of_decide_eq_false (h₁.trans (h₂.trans h))) (of_decide_eq_false (h₂.trans h))
      (of_decide_eq_false h))

abbrev Quad (I : Type) := I × I × I × I

def grid (b : Cell → Bool) (f : J → V D) : Quad J → V (Quad D) → V (Quad D) → Prop :=
  glue (tag (b (false,false)) f)
    (glue (tag (b (false,true)) f)
      (glue (tag (b (true,false)) f) (tag (b (true,true)) f)))

theorem four_slots : EitherSide (grid Prod.fst u) (grid Prod.snd v) cap cap cap cap := by
  have h := either_glue (cost_pos _) (cost_pos _) (cost_pos _) (cost_pos _)
    (slot true false) (slot true true)
  have h2 := either_glue (mul_nonneg (cost_pos _) (cost_pos _))
    (mul_nonneg (cost_pos _) (cost_pos _)) (mul_nonneg (cost_pos _) (cost_pos _))
    (mul_nonneg (cost_pos _) (cost_pos _)) (slot false true) h
  have h3 := either_glue (mul_nonneg (cost_pos _) (mul_nonneg (cost_pos _) (cost_pos _)))
    (mul_nonneg (cost_pos _) (mul_nonneg (cost_pos _) (cost_pos _)))
    (mul_nonneg (cost_pos _) (mul_nonneg (cost_pos _) (cost_pos _)))
    (mul_nonneg (cost_pos _) (mul_nonneg (cost_pos _) (cost_pos _))) (slot false false) h2
  unfold grid
  convert h3 using 1 <;> simp [← cap_eq, cost] <;> ring

end Four

section Relabel

variable {J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def relabel (e : J ≃ I) (D : Twins I) : Twins J where
  x r i := D.x (e r) (e i)
  y r i := D.y (e r) (e i)
  w r := D.w (e r)

theorem relabel_le (e : J ≃ I) {w : I → ℚ} {x : I → V I} {c : ℝ}
    (h : realM (gram w x) ≤ c • (1 : Matrix I I ℝ)) :
    realM (gram (fun r => w (e r)) (fun r i => x (e r) (e i))) ≤
      c • (1 : Matrix J J ℝ) := by
  apply Matrix.le_iff.mpr
  have hp := (Matrix.le_iff.mp h).submatrix e
  convert hp using 1
  apply Matrix.ext
  intro i j
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
    e.injective.eq_iff, realM, Matrix.of_apply, gram]
  rw [← Equiv.sum_comp e (fun r => w r * (x r (e i) * x r (e j)))]

theorem relabel_bounded (e : J ≃ I) {D : Twins I} {a b : ℝ} (h : Bounded D a b) :
    Bounded (relabel e D) a b := by
  refine ⟨⟨fun i => h.1.1 (e i),?_⟩,relabel_le e (x := D.x) (w := D.w) h.2.1,
    relabel_le e (x := D.y) (w := fun i => (D.w i)⁻¹) h.2.2⟩
  intro i j
  have hxy := h.1.2 (e i) (e j)
  rw [← Equiv.sum_comp e (fun r => D.x r (e i) * D.y r (e j))] at hxy
  simpa only [relabel, BoundGame.diag, e.injective.eq_iff] using hxy

end Relabel

section Planes

open BoundGame.Tiles

def unpack {I : Type} (w : Quad I) : Cell → I
  | (false,false) => w.1
  | (false,true) => w.2.1
  | (true,false) => w.2.2.1
  | (true,true) => w.2.2.2

def coords (I : Type) : (Cell → I) ≃ Quad I where
  toFun z := (z (false,false),z (false,true),z (true,false),z (true,true))
  invFun := unpack
  left_inv := by intro z; funext c; rcases c with ⟨a,b⟩; cases a <;> cases b <;> rfl
  right_inv := by rintro ⟨a,b,c,d⟩; rfl

theorem ten_four (w : Quad (V D)) :
    ten (unpack w) = (pairVec w.1 (pairVec w.2.1 (pairVec w.2.2.1 w.2.2.2))) ∘ coords D := by
  funext z
  simp [ten, Cell, Fintype.prod_prod_type, pairVec, coords, unpack]
  ring

theorem grid_plane {b : Cell → Bool} {f : J → V D} {w : Quad J} {x y : V (Quad D)}
    (h : grid b f w x y) (a d : ℚ) :
    plane b f (unpack w) (a • (x ∘ coords D) + d • (y ∘ coords D)) := by
  obtain ⟨x₀,y₀,_,_,h₀,⟨x₁,y₁,_,_,h₁,⟨x₂,y₂,x₃,y₃,h₂,h₃,rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩ := h
  let v : Pair Cell D := fun s =>
    if s then unpack (y₀,y₁,y₂,y₃) else unpack (x₀,x₁,x₂,x₃)
  refine ⟨v,a,d,?_,?_⟩
  · rintro ⟨s,t⟩
    cases s <;> cases t
    · simpa [v, unpack, tag, ite_apply] using h₀
    · simpa [v, unpack, tag, ite_apply] using h₁
    · simpa [v, unpack, tag, ite_apply] using h₂
    · simpa [v, unpack, tag, ite_apply] using h₃
  · simp only [v, Bool.false_eq_true, ↓reduceIte, ten_four]

def faces (b : Cell → Bool) (f : J → V D) (w : Quad J) := plane b f (unpack w)

theorem picks_to_split {b : Cell → Bool} {f : J → V D} {c : Quad J → Bool}
    {p : Quad J → Prop} {t : Bool} (ht : ∀ w, p w → c w = t)
    (h : Picks (grid b f) p cap cap) :
    ∃ s : Split (assigned (faces b f) t c), s.p = 1/121 := by
  obtain ⟨T,hT,hx⟩ := h
  apply split_at_121 (relabel_bounded (coords D) hT)
  intro r a d
  obtain ⟨w,hw,hg⟩ := hx (coords D r)
  exact ⟨w,ht w hw,grid_plane hg a d⟩

theorem one_block (c : Quad J → Bool) :
    (∃ s : Split (assigned (faces Prod.fst u) true c), s.p = 1/121) ∨
    (∃ s : Split (assigned (faces Prod.snd v) false c), s.p = 1/121) := by
  rcases four_slots (fun j => c j = true) with h | h
  · exact .inl (picks_to_split (fun _ e => e) h)
  · exact .inr (picks_to_split (fun w e => Bool.eq_false_iff.mpr e) h)

end Planes

section Threshold

variable {K : Type} [Fintype K] [DecidableEq K]
variable [Fintype I] [DecidableEq I]

/-- The positive-gain blocks alone supply the cover. -/
theorem threshold_cover {P : K → V I → Prop} (s : Finset K) (hs : 121 ≤ s.card)
    (h : ∀ k ∈ s, ∃ a : Split (P k), a.p = 1/121) :
    Cone (hits P) BoundGame.diag := by
  have ready : ∀ k, ∃ a : Split (P k), a.p = if k ∈ s then 1/121 else 0 := by
    intro k
    split
    · next hk => exact h k hk
    · exact ⟨.dummy _,rfl⟩
  choose f hf using ready
  apply cover f
  simp_rw [hf]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  have hn : (121 : ℚ) ≤ s.card := by exact_mod_cast hs
  linarith

theorem two_sides {P R : K → V I → Prop} (hk : Fintype.card K = 241)
    (h : ∀ k, (∃ a : Split (P k), a.p = 1/121) ∨ (∃ b : Split (R k), b.p = 1/121)) :
    Cone (hits P) BoundGame.diag ∨ Cone (hits R) BoundGame.diag := by
  classical
  let p := fun k => ∃ a : Split (P k), a.p = 1/121
  have he := card_filter_add_card_filter_not (s := (univ : Finset K)) p
  rw [card_univ, hk] at he
  by_cases hA : 121 ≤ (univ.filter p).card
  · exact .inl (threshold_cover _ hA fun k hm => (mem_filter.mp hm).2)
  · have hB : 121 ≤ (univ.filter (fun k => ¬p k)).card := by omega
    exact .inr (threshold_cover _ hB fun k hm => (h k).resolve_left (mem_filter.mp hm).2)

end Threshold

section Explicit

variable {K L : Type} [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
variable [Fintype I] [DecidableEq I] [Fintype T]

/-- Here the coloring records where Bob ever chooses a factor. It is a
question from a menu fixed before either response table is chosen. -/
theorem fixed_game {P R : L → V I → Prop} {S : State I T} (alive : Alive S)
    (n : Fintype.card K = 241)
    (hz : ∀ j x y, P j x → R j y → blocked S x y)
    (splits : ∀ c : L → Bool,
      (∃ a : Split (assigned P true c), a.p = 1/121) ∨
      (∃ b : Split (assigned R false c), b.p = 1/121)) :
    GameOn (density (blocks K S)) (K → L → Bool) := by
  classical
  let Q := K → L → Bool
  have hm (c : Q) := menu (two_sides (P := fun k => assigned P true (c k))
    (R := fun k => assigned R false (c k)) n (fun k => splits (c k)))
  choose F G hF hG property using hm
  apply of_frames (alive.blocks K) hF hG
  intro f g
  let uses (k : K) (j : L) := ∃ r y, (G r).x (g r) = ten y ∧ R j (y k)
  let c : Q := fun k j => decide (uses k j)
  rcases property c with h | h
  · obtain ⟨x,ex,k,j,hj,hx⟩ := h (f c)
    obtain ⟨r,y,ey,hy⟩ := of_decide_eq_true hj
    have zero : blocked (blocks K S) ((F c).x (f c)) ((G r).x (g r)) := by
      rw [ex, ey]
      exact blocked.blocks k (hz j _ _ hx hy)
    apply classical_bound _ _ (i := c) (j := r)
    · exact ite_eq_left (no_chance zero)
    · intro q r
      unfold win
      split <;> norm_num
  · obtain ⟨y,ey,k,j,hj,hy⟩ := h (g c)
    exact (of_decide_eq_false hj ⟨c,y,ey,hy⟩).elim

abbrev Questions := Fin 241 → Quad Tiles.J → Bool

theorem question_count : Fintype.card Questions = 2^150625 := by
  simp only [Questions, Quad, Tiles.J, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, ← pow_mul]

theorem tiles_964 : GameOn (density (tilesPower 241)) Questions := by
  apply fixed_game (P := faces Prod.fst Tiles.u) (R := faces Prod.snd Tiles.v)
    (Tiles.alive.blocks Cell) (Fintype.card_fin 241)
  · exact fun w => corners Tiles.zeros (unpack w)
  · exact one_block

end Explicit

/-- Number of distinct uniform question pairs in this construction. -/
theorem question_pairs : (Fintype.card Questions)^2 = 2^301250 := by
  rw [question_count, ← pow_mul]

theorem local_dimension : Fintype.card (Fin 241 → Cell → Tiles.D) = 3^964 := by
  simp only [Cell, Tiles.D, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, ← pow_mul]

theorem uniform_gap : 1 / (Fintype.card Questions : ℝ)^2 = 1 / (2 : ℝ)^301250 := by
  rw [← Nat.cast_pow, question_pairs, Nat.cast_pow, Nat.cast_ofNat]

/-- Quantitative version of the main result. The two-party resource is a
power of Tiles, without any filtering, and each party has the same Questions. -/
theorem explicit_bound_entanglement :
    Fintype.card Questions = 2^150625 ∧
    Fintype.card (Fin 241 → Cell → Tiles.D) = 3^964 ∧
    (density (tilesPower 241)).PosSemidef ∧ (density (tilesPower 241)).trace = 1 ∧
    ptA (density (tilesPower 241)) = density (tilesPower 241) ∧
    ptB (density (tilesPower 241)) = density (tilesPower 241) ∧
    density (tilesPower 241) ∉ closure (convexHull ℝ (productStates (Fin 241 → Cell → Tiles.D))) ∧
    GameOn (density (tilesPower 241)) Questions ∧
    1 / (Fintype.card Questions : ℝ)^2 = 1 / (2 : ℝ)^301250 ∧
    singlet ∉ closure (filtered (tilesPower 241)) ∧
    ∀ R ∈ closure (filtered (tilesPower 241)), 0 < R.trace.re →
      (singlet * R).trace.re / R.trace.re ≤ 1/2 := by
  have h : Alive (tilesPower 241) := (Tiles.alive.blocks Cell).blocks (Fin 241)
  have pt : PT (tilesPower 241) := (Tiles.pt.blocks Cell).blocks (Fin 241)
  have g : HasPerfectGame (density (tilesPower 241)) := ⟨Questions,inferInstance,tiles_964⟩
  exact ⟨question_count, local_dimension, density_psd h, density_trace h,
    ptA_density pt, ptB_density pt, g.entangled, tiles_964, uniform_gap, no_singlet h pt,
    fun _ hr => success_fidelity h pt hr⟩

end Quantitative


section SemanticChecks

variable [Fintype I] [Fintype T]

theorem alive_iff {S : State I T} : Alive S ↔ 0 < S.mass := by
  refine ⟨Alive.pos, ?_⟩
  intro hs
  by_contra hn
  unfold Alive at hn
  push Not at hn
  simp [State.mass, hn] at hs

/-- Zero weights are additional reasons for rejection. The inherited
blocked predicate, by itself, tests just the amplitudes. -/
theorem prob_zero_iff {S : State I T} (h : Alive S) (F G : Frame I) (a : F.L) (b : G.L) :
    prob S F G a b = 0 ↔
      F.w a = 0 ∨ G.w b = 0 ∨ blocked S (F.x a) (G.x b) := by
  constructor
  · intro he
    by_cases ha : F.w a = 0
    · exact .inl ha
    by_cases hb : G.w b = 0
    · exact .inr (.inl hb)
    right
    right
    intro t
    by_contra ht
    have pos : 0 < prob S F G a b := by
      refine div_pos (sum_pos' (fun _ _ => mul_nonneg (F.hw a)
        (mul_nonneg (G.hw b) (sq_nonneg _))) ⟨t,mem_univ _,?_⟩) h.pos
      exact mul_pos (lt_of_le_of_ne (F.hw a) (Ne.symm ha))
        (mul_pos (lt_of_le_of_ne (G.hw b) (Ne.symm hb)) (sq_pos_of_ne_zero ht))
    exact pos.ne' he
  · rintro (ha | hb | hz)
    · simp [prob, ha]
    · simp [prob, hb]
    · exact no_chance hz

theorem pt_iff {S : State I T} (h : Alive S) : PT S ↔ ptB (density S) = density S := by
  refine ⟨ptB_density, ?_⟩
  intro he i j a b
  have eq : density S (i,j) (a,b) = density S (i,b) (a,j) :=
    congrArg (fun R => R (i,j) (a,b)) he.symm
  rw [density_entry, density_entry] at eq
  exact (div_left_inj' h.pos.ne').mp (Rat.cast_injective eq)

theorem tiles_orthogonal : ∀ s t : Tiles.T,
    (∑ i, ∑ j, Tiles.S s i j * Tiles.S t i j) = if s = t then 72 else 0 := by
  simp only [Fin.sum_univ_three]
  decide +kernel

theorem tiles_kernel_gram : ∀ a b : Tiles.J,
    (∑ i, ∑ j, Tiles.u a i * Tiles.v a j * (Tiles.u b i * Tiles.v b j)) =
      if a = b then (if a = 4 then 9 else 2) else 0 := by
  simp only [Fin.sum_univ_three]
  decide +kernel

/-- Every positive-mass input admits an actual positive-trace product branch.
This also tests that the definition of filtered admits all finite input powers. -/
theorem filter_success {S : State I T} (h : Alive S) (m : ℕ) :
    ∃ A B : Matrix Bit (Fin m → I) ℂ,
      0 < (((A ⊗ₖ B) * density (blocks (Fin m) S) * (A ⊗ₖ B)ᴴ).trace).re ∧
      (A ⊗ₖ B) * density (blocks (Fin m) S) * (A ⊗ₖ B)ᴴ ∈ filtered S := by
  classical
  let R := density (blocks (Fin m) S)
  have tr : R.trace = 1 := density_trace (h.blocks (Fin m))
  obtain ⟨⟨i,j⟩, hp⟩ : ∃ p, 0 < (R p p).re := by
    by_contra! hn
    have le : (∑ p, (R p p).re) ≤ 0 := sum_nonpos fun p _ => hn p
    rw [← Complex.re_sum] at le
    change R.trace.re ≤ 0 at le
    norm_num [tr] at le
  let A : Matrix Bit (Fin m → I) ℂ := Matrix.single 0 i 1
  let B : Matrix Bit (Fin m → I) ℂ := Matrix.single 0 j 1
  refine ⟨A,B,?_,?_⟩
  · have e : A ⊗ₖ B = Matrix.single (0,0) (i,j) 1 := by
      simp only [A,B,Matrix.single_kronecker_single,one_mul]
    rw [e]
    simpa [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.single_apply, ite_mul, mul_ite, R] using hp
  · exact ⟨m,1,fun _ => A,fun _ => B,by simp⟩

end SemanticChecks

/-! ## A binary game specified entirely by subsets and equality

A question describes 121 blocks, with four nested choices of three labels
out of five in each block. An answer chooses one of its 9801 positions.
The players win exactly when the two chosen positions differ.
-/
namespace SelectionGame

open Quantitative Tiles

section Rules

variable {m n : ℕ} {Q A L : Type}

abbrev Pick (m n : ℕ) := ↥(powersetCard m (univ : Finset (Fin n)))

def enumPick (s : Pick m n) : Fin m ↪o Fin n :=
  s.val.orderEmbOfFin (mem_powersetCard.mp s.property).2

abbrev Node (m n : ℕ) (Q : Type) := Pick m n × (Fin m → Q)

def first (s : Pick 3 5) (d : D) : J := enumPick s d

def step (p : Q → A → L) (q : Node m n Q) (a : Fin m × A) : Fin n × L :=
  (enumPick q.1 a.1, p (q.2 a.1) a.2)

abbrev Tree := Node 3 5 (Node 3 5 (Node 3 5 (Pick 3 5)))
abbrev Question := Node 121 241 Tree
abbrev Answer := Fin 121 × Quad D
abbrev Board := Fin 241 × Quad J

def word : Tree → Quad D → Quad J := step (step (step first))

def position : Question → Answer → Board := step word

def payoff (q r : Question) (a b : Answer) : ℝ :=
  if position q a = position r b then 0 else 1

theorem binary (q r : Question) (a b : Answer) :
    payoff q r a b = 0 ∨ payoff q r a b = 1 := by
  unfold payoff
  split <;> simp

theorem step_injective {p : Q → A → L} (h : ∀ q, Function.Injective (p q))
    (q : Node m n Q) : Function.Injective (step p q) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  have hi : i = j := (enumPick q.1).injective (congrArg Prod.fst eq)
  subst j
  exact Prod.ext rfl (h (q.2 i) (congrArg Prod.snd eq))

theorem position_injective (q : Question) : Function.Injective (position q) :=
  step_injective (p := word) (step_injective (step_injective (step_injective
    (p := first) (fun s => (enumPick s).injective)))) q

theorem pick_card (m n : ℕ) : Fintype.card (Pick m n) = Nat.choose n m := by
  unfold Pick
  rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]

theorem node_card (m n : ℕ) (Q : Type) [Fintype Q] :
    Fintype.card (Node m n Q) = Nat.choose n m * (Fintype.card Q)^m := by
  unfold Node
  rw [Fintype.card_prod, pick_card, Fintype.card_fun, Fintype.card_fin]

theorem question_count :
    Fintype.card Question = Nat.choose 241 121 * 10^4840 := by
  have t : Nat.choose 5 3 = 10 := by decide
  have h : Fintype.card Tree = 10^40 := by
    unfold Tree
    rw [node_card, node_card, node_card, pick_card, t]
    norm_num
  unfold Question
  rw [node_card, h, ← pow_mul]

theorem answer_count : Fintype.card Answer = 9801 := by
  simp only [Answer, Quad, D, Fintype.card_prod, Fintype.card_fin]

theorem board_count : Fintype.card Board = 150625 := by
  simp only [Board, Quad, J, Fintype.card_prod, Fintype.card_fin]

end Rules

section Coloring

variable {m n : ℕ} {Q A L : Type}

/-- Every binary coloring has a monochromatic question. -/
def Monochromatic (p : Q → A → L) : Prop :=
  ∀ c : L → Prop, (∃ q, ∀ a, c (p q a)) ∨ ∃ q, ∀ a, ¬ c (p q a)

theorem pick_color (h : n + 1 = 2*m) (c : Fin n → Prop) :
    (∃ s : Pick m n, ∀ i, c (enumPick s i)) ∨ ∃ s : Pick m n, ∀ i, ¬ c (enumPick s i) := by
  classical
  have pick (X : Finset (Fin n)) (hx : m ≤ X.card) :
      ∃ s : Pick m n, ∀ i, enumPick s i ∈ X := by
    obtain ⟨s,hs,he⟩ := exists_subset_card_eq hx
    let t : Pick m n := ⟨s,mem_powersetCard.mpr ⟨subset_univ _,he⟩⟩
    exact ⟨t,fun i => hs (orderEmbOfFin_mem s _ i)⟩
  have he := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) c
  rw [card_univ, Fintype.card_fin] at he
  by_cases hn : m ≤ (univ.filter c).card
  · obtain ⟨s,hs⟩ := pick _ hn
    exact .inl ⟨s,fun i => (mem_filter.mp (hs i)).2⟩
  · have aux (x y : ℕ) (e : x+y = n) (neg : ¬ m ≤ x) : m ≤ y := by omega
    obtain ⟨s,hs⟩ := pick _ (aux _ _ he hn)
    exact .inr ⟨s,fun i => (mem_filter.mp (hs i)).2⟩

theorem step_color (h : n + 1 = 2*m) {p : Q → A → L} (hp : Monochromatic p) :
    Monochromatic (step (m := m) (n := n) p) := by
  intro c
  let color := fun k => ∃ q, ∀ a, c (k,p q a)
  rcases pick_color h color with ⟨s, hs⟩ | ⟨s,hs⟩
  · unfold color at hs
    choose q hq using hs
    exact .inl ⟨(s,q),fun a => hq a.1 a.2⟩
  · have neg := fun i => (hp fun j => c (enumPick s i, j)).resolve_left (hs i)
    choose q hq using neg
    exact .inr ⟨(s,q),fun a => hq a.1 a.2⟩

theorem monochromatic : Monochromatic position := by
  unfold position word
  apply step_color (by decide)
  apply step_color (by decide)
  apply step_color (by decide)
  apply step_color (by decide)
  exact pick_color (by decide)

theorem has_question : Nonempty Question := by
  rcases monochromatic (fun _ => True) with ⟨q,_⟩ | ⟨q,_⟩ <;> exact ⟨q⟩

theorem collision (f g : Question → Answer) :
    ∃ q r, position q (f q) = position r (g r) := by
  rcases monochromatic (fun z => ∃ r, z = position r (g r)) with ⟨q,hq⟩ | ⟨r,hr⟩
  · exact ⟨q,hq (f q)⟩
  · exact (hr (g r) ⟨r,rfl⟩).elim

theorem deterministic (f g : Question → Answer) :
    ∑ q, ∑ r, payoff q r (f q) (g r) ≤ (Fintype.card Question : ℝ)^2 - 1 := by
  obtain ⟨q,r,h⟩ := collision f g
  let v : Question → Question → ℚ := fun i j =>
    if position i (f i) = position j (g j) then 0 else 1
  have hv := classical_bound v (fun i j => by unfold v; split <;> norm_num)
    (i := q) (j := r) (by simp [v, h])
  have e (i j) : payoff i j (f i) (g j) = (v i j : ℝ) := by
    unfold v payoff
    split <;> simp
  simp only [e]
  exact_mod_cast hv

open MeasureTheory in
theorem randomized {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p s : Ω → Question → Answer → ℝ)
    (hp : ∀ z q a, 0 ≤ p z q a) (hs : ∀ z r b, 0 ≤ s z r b)
    (tp : ∀ z q, ∑ a, p z q a = 1) (ts : ∀ z r, ∑ b, s z r b = 1)
    (mp : ∀ q a, Measurable fun z => p z q a) (ms : ∀ r b, Measurable fun z => s z r b) :
    score payoff (fun q r a b => ∫ z, p z q a * s z r b ∂μ) ≤
      1 - 1 / (Fintype.card Question : ℝ)^2 := by
  have : Nonempty Question := has_question
  exact shared_bound deterministic μ p s hp hs tp ts mp ms

theorem strict_gap :
    0 < 1 / (Fintype.card Question : ℝ)^2 ∧
    1 / (Fintype.card Question : ℝ)^2 = 1 / (((Nat.choose 241 121 : ℕ) : ℝ)*10^4840)^2 := by
  have : Nonempty Question := has_question
  exact ⟨gap_pos, by rw [question_count,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]⟩

end Coloring

section Measurements

theorem first_picks (s b : Bool) (t : Pick 3 5) :
    Picks (tag b (family s)) (Set.range (first t)) (cost b) (cost (!b)) := by
  apply pick_triple s b (Set.range (first t))
    ((enumPick t).strictMono (show (0 : D) < 1 by decide))
    ((enumPick t).strictMono (show (1 : D) < 2 by decide))
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

theorem step_picks {Q A L I : Type} [Fintype I] [DecidableEq I]
    {p : Q → A → L} {P : J → V D → V D → Prop}
    {R : L → V I → V I → Prop} {a b c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ t : Pick 3 5, Picks P (Set.range (first t)) a b)
    (g : ∀ u, Picks R (Set.range (p u)) c d) (q : Node 3 5 Q) :
    Picks (glue P R) (Set.range (step p q)) (a*c) (b*d) := by
  apply picks_glue hc hd (h q.1)
  rintro _ ⟨i,rfl⟩
  obtain ⟨T,hT,hx⟩ := g (q.2 i)
  refine ⟨T,hT,fun k => ?_⟩
  obtain ⟨j,⟨u,rfl⟩,hg⟩ := hx k
  exact ⟨_,⟨(i,u),rfl⟩,hg⟩

theorem tree_picks (q : Tree) :
    Picks (grid Prod.fst u) (Set.range (word q)) cap cap ∧
    Picks (grid Prod.snd v) (Set.range (word q)) cap cap := by
  have hp (s : Bool) (b : Cell → Bool) (a d : ℝ)
      (ha : cost (b (false,false)) * (cost (b (false,true)) *
        (cost (b (true,false)) * cost (b (true,true)))) = a)
      (hd : cost (!(b (false,false))) * (cost (!(b (false,true))) *
        (cost (!(b (true,false))) * cost (!(b (true,true))))) = d) :
      Picks (grid b (family s)) (Set.range (word q)) a d := by
    subst a
    subst d
    unfold grid word
    exact step_picks (mul_nonneg (cost_pos _) (mul_nonneg (cost_pos _) (cost_pos _)))
      (mul_nonneg (cost_pos _) (mul_nonneg (cost_pos _) (cost_pos _)))
      (first_picks s _) (step_picks (mul_nonneg (cost_pos _) (cost_pos _))
        (mul_nonneg (cost_pos _) (cost_pos _)) (first_picks s _)
        (step_picks (cost_pos _) (cost_pos _) (first_picks s _) (first_picks s _))) q
  constructor
  · apply hp false Prod.fst <;> simp [← cap_eq, cost] <;> ring
  · apply hp true Prod.snd <;> simp [← cap_eq, cost] <;> ring

abbrev Block := Cell → D
abbrev Local := Fin 241 → Block

def selected (q : Question) (P : Quad J → V Block → Prop) (k : Fin 241)
    (x : V Block) : Prop := ∃ a, (position q a).1 = k ∧ P (position q a).2 x

theorem frame_for (b : Cell → Bool) (f : J → V D)
    (h : ∀ t, Picks (grid b f) (Set.range (word t)) cap cap) (q : Question) :
    ∃ (F : Frame Local) (a : F.L → Answer), F.gives BoundGame.diag ∧
      ∀ l, ∃ x, F.x l = ten x ∧
        faces b f (position q (a l)).2 (x (position q (a l)).1) := by
  let t := univ.image (enumPick q.1)
  have ht : t.card = 121 := by
    unfold t
    rw [card_image_of_injective _ (enumPick q.1).injective, card_univ,
      Fintype.card_fin]
  have hc : Cone (hits (selected q (faces b f))) BoundGame.diag := by
    apply threshold_cover t ht.ge
    intro k hk
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    obtain ⟨T,hT,hx⟩ := h (q.2 i)
    apply split_at_121 (relabel_bounded (coords D) hT)
    intro r c d
    obtain ⟨j,⟨a,rfl⟩,hg⟩ := hx (coords D r)
    exact ⟨(i,a),rfl,grid_plane hg c d⟩
  obtain ⟨F,hF,hL⟩ := hc.frame
  have ex : ∀ l, ∃ a : Answer, ∃ x, F.x l = ten x ∧
      faces b f (position q a).2 (x (position q a).1) := by
    intro l
    obtain ⟨x,he,k,a,hk,hj⟩ := hL l
    exact ⟨a,x,he,by rw [hk]; exact hj⟩
  choose a ha using ex
  exact ⟨F,a,hF,ha⟩

end Measurements

section Grouping

variable {A : Type} [DecidableEq A]

/-- Keep a single selected leaf as the reported answer of each fine effect. -/
def group (F : Frame I) (f : F.L → A) (a : A) : Matrix I I ℂ :=
  ∑ l ∈ univ.filter (fun l => f l = a), effect F l

theorem group_sum [DecidableEq I] [Fintype A] {F : Frame I}
    (h : F.gives BoundGame.diag) (f : F.L → A) : ∑ a, group F f a = 1 := by
  unfold group
  rw [sum_fiberwise, effect_sum h]

theorem group_psd [Fintype I] (F : Frame I) (f : F.L → A) (a : A) :
    (group F f a).PosSemidef :=
  Matrix.posSemidef_sum _ (fun l _ => effect_psd F l)

theorem group_entry (F : Frame I) (f : F.L → A) (a : A) (i j : I) :
    ∃ w : ℚ, group F f a i j = ↑w := by
  unfold group
  rw [Matrix.sum_apply]
  simp only [effect_entry, ← Rat.cast_sum]
  exact ⟨_,rfl⟩

variable [Fintype I] [Fintype T]

theorem group_identity (S : State I T) (F G : Frame I)
    (f : F.L → A) (g : G.L → A) (a b : A) :
    ((group F f a ⊗ₖ group G g b) * density S).trace =
      ↑(∑ i ∈ univ.filter (fun l => f l = a),
        ∑ j ∈ univ.filter (fun l => g l = b), prob S F G i j) := by
  have e : group F f a ⊗ₖ group G g b =
      ∑ i ∈ univ.filter (fun l => f l = a),
        ∑ j ∈ univ.filter (fun l => g l = b), effect F i ⊗ₖ effect G j := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [group, Matrix.sum_apply, sum_mul, mul_sum]
    exact sum_comm
  rw [e]
  simp only [Finset.sum_mul, Matrix.trace_sum, born_identity, Rat.cast_sum]

theorem group_zero (S : State I T) (F G : Frame I)
    (f : F.L → A) (g : G.L → A) (a b : A)
    (h : ∀ i j, f i = a → g j = b → blocked S (F.x i) (G.x j)) :
    born (density S) (group F f a) (group G g b) = 0 := by
  rw [born, group_identity]
  have z : (∑ i ∈ univ.filter (fun l => f l = a),
        ∑ j ∈ univ.filter (fun l => g l = b), prob S F G i j) = 0 :=
    sum_eq_zero fun i hi => sum_eq_zero fun j hj =>
      no_chance (h i j (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  rw [z,Rat.cast_zero,Complex.zero_re]

end Grouping

section Main

/-- This predicate specifies a strategy for the previously fixed equality
test on positions. No part of the scoring rule refers to a state or a POVM. -/
def Scored {Q A L : Type} [Fintype Q] [Fintype A] (p : Q → A → L)
    (V : Q → Q → A → A → ℝ) [Fintype I] [DecidableEq I] (R : Matrix (I × I) (I × I) ℂ) : Prop :=
  ∃ E H : Q → A → Matrix I I ℂ,
    (∀ q a, (E q a).PosSemidef) ∧ (∀ r b, (H r b).PosSemidef) ∧
    (∀ q, ∑ a, E q a = 1) ∧ (∀ r, ∑ b, H r b = 1) ∧
    (∀ q a i j, ∃ w : ℚ, E q a i j = ↑w) ∧
    (∀ r b i j, ∃ w : ℚ, H r b i j = ↑w) ∧
    (∀ q r a b, 0 ≤ born R (E q a) (H r b)) ∧
    (∀ q r a b, ∃ z : ℚ, ((E q a ⊗ₖ H r b) * R).trace = ↑z) ∧
    (∀ q r, ∑ a, ∑ b, born R (E q a) (H r b) = 1) ∧
    (∀ q r r' a, ∑ b, born R (E q a) (H r b) = ∑ b, born R (E q a) (H r' b)) ∧
    (∀ q q' r b, ∑ a, born R (E q a) (H r b) = ∑ a, born R (E q' a) (H r b)) ∧
    (∀ q r a b, p q a = p r b → born R (E q a) (H r b) = 0) ∧
    (∀ q r, ∑ a, ∑ b, V q r a b * born R (E q a) (H r b) = 1) ∧
    score V (fun q r a b => born R (E q a) (H r b)) = 1

abbrev Realizes [Fintype I] [DecidableEq I] (R : Matrix (I × I) (I × I) ℂ) : Prop :=
  Scored position payoff R

theorem Realizes.entangled [Fintype I] [DecidableEq I] {R : Matrix (I × I) (I × I) ℂ}
    (h : Realizes R) : R ∉ closure (convexHull ℝ (productStates I)) := by
  have : Nonempty Question := has_question
  obtain ⟨E,H,he,hh,te,th,-,-,-,-,-,-,-,-,-,score1⟩ := h
  intro sep
  have le := separable_bound deterministic he hh te th sep
  change bell payoff E H R = 1 at score1
  rw [score1] at le
  exact (sub_lt_self (1 : ℝ) strict_gap.1).not_ge le

theorem of_assignment {Q A L : Type} [Fintype Q] [Nonempty Q] [Fintype A] [DecidableEq A]
    [DecidableEq L] [Fintype I] [Fintype T] [DecidableEq I]
    (p : Q → A → L) (V : Q → Q → A → A → ℝ)
    (rule : ∀ q r a b, V q r a b = if p q a = p r b then 0 else 1)
    {S : State I T} (alive : Alive S) (F G : Q → Frame I)
    (f : ∀ q, (F q).L → A) (g : ∀ q, (G q).L → A)
    (hF : ∀ q, (F q).gives BoundGame.diag) (hG : ∀ q, (G q).gives BoundGame.diag)
    (meeting : ∀ q r i j, p q (f q i) = p r (g r j) →
      blocked S ((F q).x i) ((G r).x j)) : Scored p V (density S) := by
  let E := fun q => group (F q) (f q)
  let H := fun r => group (G r) (g r)
  let R := density S
  have te : ∀ q, ∑ a, E q a = 1 := fun q => group_sum (hF q) _
  have th : ∀ r, ∑ b, H r b = 1 := fun r => group_sum (hG r) _
  have he : ∀ q a, (E q a).PosSemidef := fun q a => group_psd _ _ _
  have hh : ∀ r b, (H r b).PosSemidef := fun r b => group_psd _ _ _
  have total (q r) : ∑ a, ∑ b, born R (E q a) (H r b) = 1 := by
    simp_rw [born_sum_right, th r, born_sum_left, te q]
    rw [born, Matrix.one_kronecker_one, Matrix.one_mul, show R.trace = 1 from density_trace alive,
      Complex.one_re]
  have zero (q r a b) (eq : p q a = p r b) :
      born R (E q a) (H r b) = 0 := by
    apply group_zero
    intro i j hi hj
    exact meeting q r i j (by rw [hi,hj]; exact eq)
  have win1 (q r) : ∑ a, ∑ b, V q r a b * born R (E q a) (H r b) = 1 := by
    rw [← total q r]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [rule]
    split
    · next e => simp [zero q r a b e]
    · exact one_mul _
  refine ⟨E,H,he,hh,te,th,fun _ _ _ _ => group_entry _ _ _ _ _,
    fun _ _ _ _ => group_entry _ _ _ _ _,?_,?_,total,?_,?_,zero,win1,score_one win1⟩
  · intro q r a b
    exact (Complex.nonneg_iff.mp (trace_mul_nonneg ((he q a).kronecker (hh r b))
      (density_psd alive))).1
  · intro q r a b
    exact ⟨_,group_identity S (F q) (G r) (f q) (g r) a b⟩
  · intro q r r' a
    rw [born_sum_right, born_sum_right, th, th]
  · intro q q' r b
    rw [born_sum_left, born_sum_left, te, te]

theorem measurements : Realizes (density (tilesPower 241)) := by
  have : Nonempty Question := has_question
  have alive : Alive (tilesPower 241) := (Tiles.alive.blocks Cell).blocks (Fin 241)
  choose F f hF hm using frame_for Prod.fst u (fun t => (tree_picks t).1)
  choose G g hG hn using frame_for Prod.snd v (fun t => (tree_picks t).2)
  refine of_assignment position payoff (fun _ _ _ _ => rfl) alive F G f g hF hG ?_
  intro q r i j eq
  obtain ⟨x,hx,hp⟩ := hm q i
  obtain ⟨y,hy,hq⟩ := hn r j
  rw [eq] at hp
  rw [hx,hy]
  exact blocked.blocks (position r (g r j)).1
    (corners Tiles.zeros (unpack (position r (g r j)).2) _ _ hp hq)

open MeasureTheory in
/-- A fixed game with 9801 answers, on the unfiltered 964-pair resource. -/
theorem selection_bound_entanglement :
    Nonempty Question ∧ Nonempty Answer ∧
    Fintype.card Question = Nat.choose 241 121 * 10^4840 ∧
    Fintype.card Answer = 9801 ∧
    Fintype.card Local = 3^964 ∧
    (density (tilesPower 241)).PosSemidef ∧ (density (tilesPower 241)).trace = 1 ∧
    ptA (density (tilesPower 241)) = density (tilesPower 241) ∧
    ptB (density (tilesPower 241)) = density (tilesPower 241) ∧
    density (tilesPower 241) ∉ closure (convexHull ℝ (productStates Local)) ∧
    Realizes (density (tilesPower 241)) ∧
    singlet ∉ closure (filtered (tilesPower 241)) ∧
    (∀ R ∈ closure (filtered (tilesPower 241)), 0 < R.trace.re →
      (singlet * R).trace.re / R.trace.re ≤ 1/2) ∧
    (∀ f g : Question → Answer,
      ∑ q, ∑ r, payoff q r (f q) (g r) ≤ (Fintype.card Question : ℝ)^2 - 1) ∧
    0 < 1 / (Fintype.card Question : ℝ)^2 ∧
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (p s : Ω → Question → Answer → ℝ),
      (∀ z q a, 0 ≤ p z q a) → (∀ z r b, 0 ≤ s z r b) →
      (∀ z q, ∑ a, p z q a = 1) → (∀ z r, ∑ b, s z r b = 1) →
      (∀ q a, Measurable fun z => p z q a) → (∀ r b, Measurable fun z => s z r b) →
      score payoff (fun q r a b => ∫ z, p z q a * s z r b ∂μ) ≤
        1 - 1 / (Fintype.card Question : ℝ)^2 := by
  have h : Alive (tilesPower 241) := (Tiles.alive.blocks Cell).blocks (Fin 241)
  have pt : PT (tilesPower 241) := (Tiles.pt.blocks Cell).blocks (Fin 241)
  exact ⟨has_question,inferInstance,question_count,answer_count,local_dimension,density_psd h,
    density_trace h,ptA_density pt,ptB_density pt,measurements.entangled,measurements,
    no_singlet h pt,fun _ hr => success_fidelity h pt hr,deterministic,strict_gap.1,
    fun _ _ μ _ p s => randomized μ p s⟩

end Main

end SelectionGame


end PPTGame
end

/-! ## Exact classical score and deletion of a question

Each question on Alice's side can be made part of the only losing pair.
The construction uses just the ordered subsets in the referee.
-/

noncomputable section
namespace PPTGame
namespace SelectionGame

section Exact

variable {m n : ℕ} {Q A L : Type}

theorem paired_pick [NeZero m] (h : n + 1 = 2*m) (s : Pick m n) :
    ∃ (t : Pick m n) (c : Fin n), c ∈ s.val ∧ c ∈ t.val ∧
      ∀ k, k ∈ s.val ∨ k ∈ t.val := by
  let c := enumPick s 0
  have hc : c ∈ s.val := orderEmbOfFin_mem s.val _ _
  have hc' : c ∉ s.valᶜ := fun h' => mem_compl.mp h' hc
  have card : (insert c s.valᶜ).card = m := by
    rw [card_insert_of_notMem hc', card_compl, Fintype.card_fin,
      (mem_powersetCard.mp s.property).2]
    omega
  refine ⟨⟨insert c s.valᶜ, mem_powersetCard.mpr ⟨subset_univ _, card⟩⟩,
    c,hc,mem_insert_self _ _,fun k => ?_⟩
  by_cases hk : k ∈ s.val
  · exact .inl hk
  · exact .inr (mem_insert_of_mem (mem_compl.mpr hk))

theorem pick_rank (s : Pick m n) {c : Fin n} (hc : c ∈ s.val) (x : Pick m n) :
    ∃ i, enumPick x i ∈ s.val → x = s ∧ enumPick x i = c := by
  have rank (t : Pick m n) (k : Fin n) (hk : k ∈ t.val) : ∃ i, enumPick t i = k := by
    change k ∈ Set.range (enumPick t)
    rw [enumPick, range_orderEmbOfFin]
    exact hk
  by_cases he : x = s
  · subst x
    obtain ⟨i,hi⟩ := rank s c hc
    exact ⟨i,fun _ => ⟨rfl,hi⟩⟩
  · have hns : ¬ x.val ⊆ s.val := by
      intro ht
      apply he
      apply Subtype.ext
      apply eq_of_subset_of_card_le ht
      rw [(mem_powersetCard.mp x.property).2, (mem_powersetCard.mp s.property).2]
    obtain ⟨k,hk,hn⟩ := not_subset.mp hns
    obtain ⟨i,hi⟩ := rank x k hk
    exact ⟨i,fun h' => (hn (hi ▸ h')).elim⟩

theorem first_exception (s : Pick 3 5) :
    ∃ (t : Pick 3 5) (f g : Pick 3 5 → Tiles.D),
      ∀ x y, first x (f x) = first y (g y) → x = s ∧ y = t := by
  obtain ⟨t,c,hc,hd,cover⟩ := paired_pick (by decide) s
  choose f hf using pick_rank s hc
  choose g hg using pick_rank t hd
  refine ⟨t,f,g,fun x y h => ?_⟩
  change enumPick x (f x) = enumPick y (g y) at h
  have hb := hg y
  rw [← h] at hb
  have e : enumPick x (f x) = c :=
    (cover _).elim (fun k => (hf x k).2) (fun k => (hb k).2)
  exact ⟨(hf x (e.symm ▸ hc)).1,(hb (e.symm ▸ hd)).1⟩

theorem branch_rank (s : Pick m n) {c : Fin n} (hc : c ∈ s.val) (u : Fin n → Q)
    (x : Node m n Q) :
    ∃ i, enumPick x.1 i ∈ s.val → x.2 i = u (enumPick x.1 i) →
      x = (s,fun j => u (enumPick s j)) ∧ enumPick x.1 i = c := by
  by_cases h : ∀ j, x.2 j = u (enumPick x.1 j)
  · obtain ⟨i,hi⟩ := pick_rank s hc x.1
    refine ⟨i,fun hk _ => ⟨Prod.ext (hi hk).1 ?_,(hi hk).2⟩⟩
    change x.2 = (fun j => u (enumPick s j))
    rw [← (hi hk).1]
    exact funext h
  · obtain ⟨j,hj⟩ := not_forall.mp h
    exact ⟨j,fun _ he => (hj he).elim⟩

theorem step_exception [NeZero m] (h : n + 1 = 2*m) {p : Q → A → L}
    (hp : ∀ q, ∃ (r : Q) (f g : Q → A), ∀ x y, p x (f x) = p y (g y) → x = q ∧ y = r)
    (q : Node m n Q) :
    ∃ (r : Node m n Q) (f g : Node m n Q → Fin m × A),
      ∀ x y, step p x (f x) = step p y (g y) → x = q ∧ y = r := by
  obtain ⟨s,a⟩ := q
  obtain ⟨t,c,hc,hd,cover⟩ := paired_pick h s
  let u := Function.extend (enumPick s) a (fun _ => a 0)
  have hu : (fun i => u (enumPick s i)) = a :=
    funext ((enumPick s).injective.extend_apply a (fun _ => a 0))
  choose v f g hv using fun k => hp (u k)
  choose i hi using branch_rank s hc u
  choose j hj using branch_rank t hd v
  refine ⟨(t,fun l => v (enumPick t l)),
    fun x => (i x, f (enumPick x.1 (i x)) (x.2 (i x))),
    fun y => (j y, g (enumPick y.1 (j y)) (y.2 (j y))), fun x y e => ?_⟩
  have e₁ : enumPick x.1 (i x) = enumPick y.1 (j y) := congrArg Prod.fst e
  have e₂ : p (x.2 (i x)) (f (enumPick x.1 (i x)) (x.2 (i x))) =
      p (y.2 (j y)) (g (enumPick y.1 (j y)) (y.2 (j y))) := congrArg Prod.snd e
  have hb := hj y
  rw [← e₁] at e₂ hb
  obtain ⟨hx,hy⟩ := hv _ _ _ e₂
  have ha := hi x
  rw [hu] at ha
  have eq : enumPick x.1 (i x) = c :=
    (cover _).elim (fun k => (ha k hx).2) (fun k => (hb k hy).2)
  exact ⟨(ha (eq.symm ▸ hc) hx).1,(hb (eq.symm ▸ hd) hy).1⟩

theorem unique_loss (q : Question) :
    ∃ (r : Question) (f g : Question → Answer),
      ∀ x y, position x (f x) = position y (g y) ↔ x = q ∧ y = r := by
  have aux : ∀ s : Question, ∃ (t : Question) (f g : Question → Answer),
      ∀ x y, position x (f x) = position y (g y) → x = s ∧ y = t := by
    unfold position word
    apply step_exception (by decide)
    apply step_exception (by decide)
    apply step_exception (by decide)
    apply step_exception (by decide)
    exact first_exception
  obtain ⟨r,f,g,h⟩ := aux q
  obtain ⟨u,v,e⟩ := collision f g
  obtain ⟨hu,hv⟩ := h u v e
  subst u v
  refine ⟨r,f,g,fun x y => ⟨h x y,?_⟩⟩
  rintro ⟨rfl,rfl⟩
  exact e

theorem sum_except {X : Type} [Fintype X] [DecidableEq X] (q r : X) :
    (∑ x : X, ∑ y : X, (1 - (if y = r then (if x = q then 1 else 0) else 0) : ℝ)) =
      (Fintype.card X : ℝ)^2 - 1 := by
  simp [sum_sub_distrib, sq]

/-- Any prescribed question on Alice's side can occur in the sole losing pair. -/
theorem exact_classical (q : Question) :
    ∃ (r : Question) (f g : Question → Answer),
      (∀ x y, payoff x y (f x) (g y) = 0 ↔ x = q ∧ y = r) ∧
      (∑ x, ∑ y, payoff x y (f x) (g y)) = (Fintype.card Question : ℝ)^2 - 1 ∧
      score payoff (fun x y a b => (if a = f x then 1 else 0) * (if b = g y then 1 else 0)) =
        1 - 1 / (Fintype.card Question : ℝ)^2 := by
  classical
  obtain ⟨r,f,g,h⟩ := unique_loss q
  have eq (x y : Question) : payoff x y (f x) (g y) =
      1 - (if y = r then (if x = q then 1 else 0) else 0) := by
    rw [payoff, if_congr (h x y) rfl rfl]
    by_cases hx : x = q <;> by_cases hy : y = r <;> simp [hx,hy]
  have total : (∑ x, ∑ y, payoff x y (f x) (g y)) = (Fintype.card Question : ℝ)^2 - 1 := by
    simp_rw [eq]
    exact sum_except q r
  refine ⟨r,f,g,fun x y => ?_,total,?_⟩
  · simp [payoff,h]
  · have hc : (Fintype.card Question : ℝ) ≠ 0 := by
      have : Nonempty Question := ⟨q⟩
      exact_mod_cast Fintype.card_ne_zero
    have e (x y : Question) :
        (∑ a, ∑ b, payoff x y a b *
          ((if a = f x then 1 else 0) * (if b = g y then 1 else 0))) =
        payoff x y (f x) (g y) := by
      simp [mul_ite]
    unfold score
    simp_rw [e]
    rw [total,sub_div,div_self (pow_ne_zero 2 hc)]

/-- Each side's question set is minimal for this rule under whole-question deletion. -/
theorem deletion (q : Question) :
    ∃ (f g : Question → Answer),
      (∀ x y, x ≠ q → payoff x y (f x) (g y) = 1) ∧
      (∀ x y, y ≠ q → payoff x y (g x) (f y) = 1) := by
  obtain ⟨r,f,g,h⟩ := unique_loss q
  refine ⟨f,g,fun x y hn => ?_,fun x y hn => ?_⟩
  · exact ite_eq_right (fun e => hn ((h x y).mp e).1)
  · exact ite_eq_right (fun e => hn ((h y x).mp e.symm).1)

end Exact
end SelectionGame
end PPTGame
end

/-! ## The specific reported effects of the manuscript

Use the physical order of the block indices. A telescoping proof of the
POVM equation avoids any choice of a report for a fine measurement.
-/

noncomputable section
namespace PPTGame
namespace Direct

open Quantitative SelectionGame Tiles

variable {I K T : Type} {m n : ℕ}

section Tensor

variable [Fintype K] [DecidableEq K]

/-- Linear in the factor at k. The other factors are U j. -/
def slotAt (U : K → M I) (k : K) : M I →ₗ[ℚ] M (K → I) where
  toFun A := tenM (fun j => if j = k then A else U j)
  map_add' A B := by
    funext r s
    simp only [Pi.add_apply, fiber, add_mul]
  map_smul' w A := by
    funext r s
    simp only [fiber, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem slot_self (U : K → M I) (k : K) : slotAt U k (U k) = tenM U := by
  change tenM (fun j => if j = k then U k else U j) = _
  congr 1
  funext j
  by_cases h : j = k <;> simp [h]

end Tensor

section Ordered

def front (X Y : Fin n → M I) (d : ℕ) (k : Fin n) : M I :=
  if k.val < d then X k else Y k

theorem switch_at (X Y : Fin n → M I) (i : Fin n) :
    slotAt (front X Y i.val) i (Y i - X i) =
      tenM (front X Y i.val) - tenM (front X Y (i.val+1)) := by
  rw [map_sub]
  have hy : Y i = front X Y i.val i := by simp [front]
  have hx : slotAt (front X Y i.val) i (X i) = tenM (front X Y (i.val+1)) := by
    change tenM (fun k => if k = i then X i else front X Y i.val k) = _
    congr 1
    funext k
    by_cases e : k = i
    · subst k
      simp [front]
    · have ne : k.val ≠ i.val := fun he => e (Fin.ext he)
      have he : k.val < i.val+1 ↔ k.val < i.val := by omega
      simp only [ite_eq_right e,front,he]
  rw [hx,hy,slot_self]

theorem telescope (X Y : Fin n → M I) :
    (∑ i : Fin n, slotAt (front X Y i.val) i (Y i - X i)) = tenM Y - tenM X := by
  have e₀ : front X Y 0 = Y := by funext k; simp [front]
  have e₁ : front X Y n = X := by funext k; simp [front,k.isLt]
  simp_rw [switch_at]
  rw [← Finset.sum_range
    (fun i => tenM (front X Y i) - tenM (front X Y (i+1))),
    sum_range_sub' (fun i => tenM (front X Y i)),e₀,e₁]

theorem tensor_gap {X Y : Fin n → M I} {P : Fin n → V I → Prop}
    (hx : ∀ i, Cone (P i) (X i)) (hy : ∀ i, Cone (P i) (Y i))
    (hd : ∀ i, Cone (P i) (Y i - X i)) :
    Cone (fun z => ∃ x, z = ten x ∧ ∀ i, P i (x i)) (tenM Y - tenM X) := by
  rw [← telescope]
  apply Cone.sum
  intro i _
  apply Cone.tensor
  intro j
  by_cases h : j = i
  · subst j
    simpa only [↓reduceIte] using hd i
  · rw [ite_eq_right h]
    unfold front
    split
    · exact hx j
    · exact hy j

variable [DecidableEq I]

/-- Expanded Eq. (13), one operator per answer. -/
def report (R : Fin n → M I) (i : Fin n) (A C : M I) : M (Fin n → I) :=
  slotAt R i A + (slotAt (front R (fun _ => BoundGame.diag) i.val) i C - slotAt R i C)

theorem report_cone [Fintype I] {P : V I → Prop} {R : Fin n → M I}
    (hr : ∀ i, Positive (R i)) (hc : ∀ i, Positive (BoundGame.diag - R i))
    (i : Fin n) {A C : M I} (ha : Cone P A) (hb : Cone P C) :
    Cone (fun z => ∃ x, z = ten x ∧ P (x i)) (report R i A C) := by
  let Q : Fin n → V I → Prop := fun k x => k = i → P x
  let F := fun (Z : M I) (U : Fin n → M I) (k : Fin n) => if k = i then Z else U k
  let B := front R (fun _ => BoundGame.diag) i.val
  have lift (Z : M I) (hZ : Cone P Z) (U : Fin n → M I) (hU : ∀ k, Positive (U k)) :
      ∀ k, Cone (Q k) (F Z U k) := by
    intro k
    unfold F
    by_cases h : k = i
    · rw [ite_eq_left h]
      exact hZ.mono fun _ hp _ => hp
    · rw [ite_eq_right h]
      exact (hU k).mono fun _ _ he => (h he).elim
  have pos : ∀ k, Positive (B k) := by
    intro k
    unfold B front
    split
    · exact hr k
    · exact Cone.all
  have diff : ∀ k, Cone (Q k) (F C B k - F C R k) := by
    intro k
    unfold F
    by_cases h : k = i
    · rw [ite_eq_left h,ite_eq_left h,sub_self]
      exact .zero
    · rw [ite_eq_right h,ite_eq_right h]
      unfold B front
      split
      · rw [sub_self]
        exact .zero
      · exact (hc k).mono fun _ _ he => (h he).elim
  have cone := (Cone.tensor (lift A ha R hr)).add
    (tensor_gap (lift C hb R hr) (lift C hb B pos) diff)
  exact cone.mono fun _ ⟨x,e,hx⟩ => ⟨x,e,hx i rfl⟩

theorem report_sum {L : Type} [Fintype L] [NeZero m]
    (e : Fin m ↪o Fin n) (R : Fin n → M I) (A C : Fin m → L → M I)
    (ho : ∀ k ∉ Set.range e, R k = BoundGame.diag)
    (hc : ∀ i, ∑ a, C i a = BoundGame.diag - R (e i))
    (ha : ∀ i, ∑ a, A i a = (∑ a, C i a) + (1/(m:ℚ)) • R (e i)) :
    ∑ a : Fin m × L, report R (e a.1) (A a.1 a.2) (C a.1 a.2) = BoundGame.diag := by
  let g (k : Fin n) :=
    slotAt (front R (fun _ => BoundGame.diag) k.val) k (BoundGame.diag - R k)
  have one (i : Fin m) :
      ∑ a, report R (e i) (A i a) (C i a) = g (e i) + (1/(m:ℚ)) • tenM R := by
    simp only [report, sum_add_distrib, sum_sub_distrib, ← map_sum]
    rw [ha, map_add, map_smul, slot_self, hc]
    unfold g
    abel
  have main : ∑ i, g (e i) = BoundGame.diag - tenM R := by
    have extg : ∑ i, g (e i) = ∑ k, g k := by
      refine Fintype.sum_of_injective e e.injective _ _ ?_ (fun _ => rfl)
      intro k hk
      unfold g
      rw [ho k hk,sub_self,map_zero]
    rw [extg]
    unfold g
    rw [telescope R (fun _ => BoundGame.diag),ten_diag]
  have extra : (∑ _ : Fin m, (1/(m:ℚ)) • tenM R) = tenM R := by
    funext x y
    rw [sum_at, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [Pi.smul_apply,smul_eq_mul]
    have hm : (m:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne m
    field_simp
  rw [Fintype.sum_prod_type]
  simp_rw [one]
  rw [sum_add_distrib,main,extra,sub_add_cancel]

end Ordered

section Columns

/-- At each node the three labels determine the columns, duals and weights. -/
def nodeData (s b : Bool) (q : Pick 3 5) : Twins D :=
  let T := triple (family s (first q 0)) (family s (first q 1)) (family s (first q 2))
  if b then ⟨T.y,T.x,fun i => (T.w i)⁻¹⟩ else T

theorem node_bound (s b : Bool) (q : Pick 3 5) :
    Bounded (nodeData s b q) (cost b) (cost (!b)) ∧
      ∀ r, tag b (family s) (first q r) ((nodeData s b q).x r) ((nodeData s b q).y r) := by
  have h := tables s (first q 0) (first q 1) (first q 2)
    ((enumPick q).strictMono (show (0 : D) < 1 by decide))
    ((enumPick q).strictMono (show (1 : D) < 2 by decide))
  have hb := triple_bound h.1 h.2
  constructor
  · cases b
    · exact hb
    · exact swap_bounded hb
  · intro r
    cases b <;> fin_cases r <;> rfl

theorem join_bound {J U W : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {P : U → V I → V I → Prop} {Q : W → V J → V J → Prop}
    {u : I → U} {v : I → J → W} {B : Twins I} {E : I → Twins J}
    {a b c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : Bounded B a b ∧ ∀ i, P (u i) (B.x i) (B.y i))
    (g : ∀ i, Bounded (E i) c d ∧ ∀ j, Q (v i j) ((E i).x j) ((E i).y j)) :
    Bounded (branch B E) (a*c) (b*d) ∧
      ∀ r, glue P Q (u r.1,v r.1 r.2) ((branch B E).x r) ((branch B E).y r) := by
  refine ⟨branch_bounded hc hd h.1 (fun i => (g i).1),?_⟩
  rintro ⟨i,j⟩
  exact ⟨_,_,_,_,h.2 i,(g i).2 j,rfl,rfl⟩

/-- Alice uses rows, Bob uses columns. -/
def bit (s : Bool) : Cell → Bool := if s then Prod.snd else Prod.fst

def treeData (s : Bool) (b : Cell → Bool) (q : Tree) : Twins (Quad D) :=
  branch (nodeData s (b (false,false)) q.1) fun i =>
    branch (nodeData s (b (false,true)) (q.2 i).1) fun j =>
      branch (nodeData s (b (true,false)) ((q.2 i).2 j).1) fun k =>
        nodeData s (b (true,true)) (((q.2 i).2 j).2 k)

def treeCost (b : Cell → Bool) :=
  cost (b (false,false)) * (cost (b (false,true)) *
    (cost (b (true,false)) * cost (b (true,true))))

theorem tree_bound (s : Bool) (b : Cell → Bool) (q : Tree) :
    Bounded (treeData s b q) (treeCost b) (treeCost fun c => !(b c)) ∧
      ∀ r, grid b (family s) (word q r) ((treeData s b q).x r) ((treeData s b q).y r) := by
  exact join_bound (mul_nonneg (cost_pos _) (mul_nonneg (cost_pos _) (cost_pos _)))
    (mul_nonneg (cost_pos _) (mul_nonneg (cost_pos _) (cost_pos _)))
    (node_bound s (b (false,false)) q.1) fun i =>
      join_bound (mul_nonneg (cost_pos _) (cost_pos _)) (mul_nonneg (cost_pos _) (cost_pos _))
        (node_bound s (b (false,true)) (q.2 i).1) fun j =>
          join_bound (cost_pos _) (cost_pos _)
            (node_bound s (b (true,false)) ((q.2 i).2 j).1) fun k =>
              node_bound s (b (true,true)) (((q.2 i).2 j).2 k)

def dataAt (s : Bool) (q : Tree) : Twins Block :=
  relabel (coords D) (treeData s (bit s) q)

theorem data_bound (s : Bool) (q : Tree) : Bounded (dataAt s q) cap cap := by
  have h := (tree_bound s (bit s) q).1
  have e : treeCost (bit s) = cap := by
    cases s <;> simp [treeCost,bit,← cap_eq,cost] <;> ring
  have f : treeCost (fun c => !(bit s c)) = cap := by
    cases s <;> simp [treeCost,bit,← cap_eq,cost] <;> ring
  rw [e,f] at h
  exact relabel_bounded _ h

theorem data_plane (s : Bool) (q : Tree) (r : Quad D) (a b : ℚ) :
    faces (bit s) (family s) (word q r)
      (a • (dataAt s q).x (unpack r) + b • (dataAt s q).y (unpack r)) := by
  exact grid_plane ((tree_bound s (bit s) q).2 r) a b

end Columns

section LocalEffects

def leaf (B : Twins I) (t : ℚ) (r : I) : M I :=
  (B.w r / 4) • ket (B.x r + (t / B.w r) • B.y r)

def plus (B : Twins I) (r : I) : M I := (1/121 : ℚ) • leaf B 1 r

def minus (B : Twins I) (r : I) : M I := (1/120 : ℚ) • leaf B (-1) r

theorem leaf_cone {P : V I → Prop} {B : Twins I} (r : I) (h : 0 < B.w r)
    (hp : ∀ a b : ℚ, P (a • B.x r + b • B.y r)) (t : ℚ) :
    Cone P (leaf B t r) := by
  apply Cone.scale _ (div_nonneg h.le (by norm_num))
  apply Cone.gen
  simpa only [one_smul] using hp 1 (t / B.w r)

variable [Fintype I] [DecidableEq I]

def residual (B : Twins I) : M I :=
  (1/120 : ℚ) • ((121 : ℚ) • BoundGame.diag - polarized B 1)

omit [DecidableEq I] in
theorem leaf_sum (B : Twins I) (t : ℚ) : ∑ r, leaf B t r = polarized B t := by
  funext i j
  rw [sum_at]
  rfl

theorem residual_pos {B : Twins I} (hd : Bounded B cap cap) : Positive (residual B) := by
  have ex := polarized_eq hd.1 1 (by norm_num)
  have hreal : (4 : ℝ) • realM (polarized B 1) =
      B.F + B.G + (2 : ℝ) • (1 : Matrix I I ℝ) := by
    have e := congrArg realM ex
    rw [realM_smul, realM_add, realM_add, realM_smul, realM_diag] at e
    norm_num at e
    exact e
  apply Cone.scale _ (by norm_num)
  apply psd_cone
  have h := Matrix.le_iff.mp (reciprocal_bound hd.1.FG hd.2.1 hd.2.2)
  apply unscale_psd (c := 4) (by norm_num)
  rw [realM_sub, realM_smul, realM_diag, smul_sub, hreal]
  convert h using 1
  ext i j
  simp [Matrix.smul_apply]
  ring

theorem local_sum {B : Twins I} (hd : Dual B) :
    (∑ r, minus B r) = BoundGame.diag - residual B ∧
    (∑ r, plus B r) = (∑ r, minus B r) + (1/121 : ℚ) • residual B := by
  have ex := polarized_eq hd 1 (by norm_num)
  have ey := polarized_eq hd (-1) (by norm_num)
  have diff : polarized B 1 - polarized B (-1) = BoundGame.diag := by
    funext i j
    have hx := congrFun (congrFun ex i) j
    have hy := congrFun (congrFun ey i) j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy
    change polarized B 1 i j - polarized B (-1) i j = BoundGame.diag i j
    linarith
  simp only [plus, minus, ← Finset.smul_sum, leaf_sum, residual, ← diff]
  constructor <;> funext i j <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring

theorem complement_pos {B : Twins I} (hd : Dual B) :
    Positive (BoundGame.diag - residual B) := by
  rw [← (local_sum hd).1]
  apply Cone.sum
  intro r _
  exact .scale _ (by norm_num) (leaf_cone r (hd.1 r) (fun _ _ => trivial) (-1))

end LocalEffects

section Blocks

/-- Physical block residual. Unselected blocks carry the identity. -/
def remaining (s : Bool) (q : Question) : Fin 241 → M Block :=
  Function.extend (enumPick q.1) (fun i => residual (dataAt s (q.2 i)))
    (fun _ => BoundGame.diag)

theorem remaining_in (s : Bool) (q : Question) (i : Fin 121) :
    remaining s q (enumPick q.1 i) = residual (dataAt s (q.2 i)) :=
  (enumPick q.1).injective.extend_apply _ _ _

theorem remaining_out (s : Bool) (q : Question) (k : Fin 241) (h : k ∉ Set.range (enumPick q.1)) :
    remaining s q k = BoundGame.diag :=
  Function.extend_apply' _ _ k h

theorem remaining_pos (s : Bool) (q : Question) (k : Fin 241) :
    Positive (remaining s q k) ∧ Positive (BoundGame.diag - remaining s q k) := by
  by_cases h : k ∈ Set.range (enumPick q.1)
  · obtain ⟨i,rfl⟩ := h
    rw [remaining_in]
    exact ⟨residual_pos (data_bound s (q.2 i)),complement_pos (data_bound s (q.2 i)).1⟩
  · rw [remaining_out s q k h,sub_self]
    exact ⟨Cone.all,.zero⟩

/-- Rational entries of the displayed POVM on all 241 blocks. -/
def entries (s : Bool) (q : Question) (a : Answer) : M Local :=
  let B := dataAt s (q.2 a.1)
  report (remaining s q) (enumPick q.1 a.1) (plus B (unpack a.2)) (minus B (unpack a.2))

theorem entries_sum (s : Bool) (q : Question) : ∑ a, entries s q a = BoundGame.diag := by
  have reindex (Z : Block → M Block) : ∑ a : Quad D, Z (unpack a) = ∑ r, Z r :=
    Equiv.sum_comp (coords D).symm Z
  refine report_sum (enumPick q.1) (remaining s q)
    (fun i a => plus (dataAt s (q.2 i)) (unpack a))
    (fun i a => minus (dataAt s (q.2 i)) (unpack a))
    (remaining_out s q) ?_ ?_
  · intro i
    rw [remaining_in, reindex]
    exact (local_sum (data_bound s (q.2 i)).1).1
  · intro i
    rw [remaining_in, reindex, reindex]
    simpa only [Nat.cast_ofNat] using (local_sum (data_bound s (q.2 i)).1).2

theorem entries_cone (s : Bool) (q : Question) (a : Answer) :
    Cone (fun z => ∃ x, z = ten x ∧
      faces (bit s) (family s) (position q a).2 (x (position q a).1)) (entries s q a) := by
  have h (t : ℚ) : Cone (faces (bit s) (family s) (word (q.2 a.1) a.2))
      (leaf (dataAt s (q.2 a.1)) t (unpack a.2)) :=
    leaf_cone _ ((data_bound s (q.2 a.1)).1.1 _) (data_plane s (q.2 a.1) a.2) t
  exact report_cone (fun k => (remaining_pos s q k).1) (fun k => (remaining_pos s q k).2)
    (enumPick q.1 a.1) (.scale _ (by norm_num) (h 1)) (.scale _ (by norm_num) (h (-1)))

end Blocks

section Lift

/-- The standard coefficient embedding applied to a rational matrix. -/
def toComplex (U : M I) : Matrix I I ℂ := Matrix.of fun i j => (U i j : ℂ)

theorem toComplex_sum {A : Type} [Fintype A] [DecidableEq I] {U : A → M I}
    (h : ∑ a, U a = BoundGame.diag) : ∑ a, toComplex (U a) = 1 := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [toComplex, Matrix.of_apply, ← Rat.cast_sum, ← sum_at, h,
    BoundGame.diag, Matrix.one_apply]
  split <;> simp

/-- A cone decomposition of one already fixed effect is used only to
check positivity and the trace. Its entire label set gives this effect. -/
theorem cone_frame {P : V I → Prop} {U : M I} (h : Cone P U) :
    ∃ F : Frame I, group F (fun _ => ()) () = toComplex U ∧ ∀ l, P (F.x l) := by
  obtain ⟨F,hF,hp⟩ := h.frame
  refine ⟨F,?_,hp⟩
  have all : (univ : Finset F.L).filter (fun _ => () = ()) = univ :=
    filter_true_of_mem (fun _ _ => rfl)
  rw [group, all]
  ext i j
  simp only [Matrix.sum_apply, effect_entry,
    ← Rat.cast_sum,hF i j,toComplex,Matrix.of_apply]

variable [Fintype I] [Fintype T]

theorem toComplex_pos {P : V I → Prop} {U : M I} (h : Cone P U) :
    (toComplex U).PosSemidef := by
  obtain ⟨F,he,_⟩ := cone_frame h
  rw [← he]
  exact group_psd _ _ _

theorem toComplex_trace (S : State I T) {P Q : V I → Prop} {U V' : M I}
    (h : Cone P U) (g : Cone Q V') :
    (∃ z : ℚ, ((toComplex U ⊗ₖ toComplex V') * density S).trace = ↑z) ∧
    ((∀ x y, P x → Q y → blocked S x y) → born (density S) (toComplex U) (toComplex V') = 0) := by
  obtain ⟨F,hF,hp⟩ := cone_frame h
  obtain ⟨G,hG,hq⟩ := cone_frame g
  rw [← hF, ← hG]
  exact ⟨⟨_,group_identity _ _ _ _ _ _ _⟩,fun meet =>
    group_zero _ _ _ _ _ _ _ fun i j _ _ => meet _ _ (hp i) (hq j)⟩

end Lift

/-- The two explicit local POVMs, with false for Alice and true for Bob. -/
def povm (s : Bool) (q : Question) (a : Answer) : Matrix Local Local ℂ :=
  toComplex (entries s q a)

theorem povm_pos (s : Bool) (q : Question) (a : Answer) :
    (povm s q a).PosSemidef :=
  toComplex_pos (entries_cone s q a)

theorem povm_sum (s : Bool) (q : Question) : ∑ a, povm s q a = 1 :=
  toComplex_sum (entries_sum s q)

theorem povm_trace (q r : Question) (a b : Answer) :
    (∃ z : ℚ, ((povm false q a ⊗ₖ povm true r b) * density (tilesPower 241)).trace = ↑z) ∧
    (position q a = position r b →
      born (density (tilesPower 241)) (povm false q a) (povm true r b) = 0) := by
  have h := toComplex_trace (tilesPower 241) (entries_cone false q a) (entries_cone true r b)
  refine ⟨h.1,fun eq => h.2 ?_⟩
  rintro _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
  rw [eq] at hx
  exact blocked.blocks (position r b).1
    (corners Tiles.zeros (unpack (position r b).2) _ _ hx hy)


section Abstract

variable {Q A L : Type} [Fintype Q] [Nonempty Q] [Fintype A] [DecidableEq L]
  [Fintype I] [DecidableEq I]

/-- From two complete positive families and the collision zeros, deduce
a normalized nonsignaling distribution and unit score. -/
theorem consequences (R : Matrix (I × I) (I × I) ℂ) (hR : R.PosSemidef) (ht : R.trace = 1)
    (p : Q → A → L) (V : Q → Q → A → A → ℝ)
    (rule : ∀ q r a b, V q r a b = if p q a = p r b then 0 else 1)
    (E H : Q → A → Matrix I I ℂ)
    (he : ∀ q a, (E q a).PosSemidef) (hh : ∀ r b, (H r b).PosSemidef)
    (te : ∀ q, ∑ a, E q a = 1) (th : ∀ r, ∑ b, H r b = 1)
    (h : ∀ q r a b, (∃ z : ℚ, ((E q a ⊗ₖ H r b) * R).trace = ↑z) ∧
      (p q a = p r b → born R (E q a) (H r b) = 0)) :
    (∀ q r a b, 0 ≤ born R (E q a) (H r b)) ∧
    (∀ q r a b, ∃ z : ℚ, ((E q a ⊗ₖ H r b) * R).trace = ↑z) ∧
    (∀ q r, ∑ a, ∑ b, born R (E q a) (H r b) = 1) ∧
    (∀ q r r' a, ∑ b, born R (E q a) (H r b) = ∑ b, born R (E q a) (H r' b)) ∧
    (∀ q q' r b, ∑ a, born R (E q a) (H r b) = ∑ a, born R (E q' a) (H r b)) ∧
    (∀ q r a b, p q a = p r b → born R (E q a) (H r b) = 0) ∧
    (∀ q r, ∑ a, ∑ b, V q r a b * born R (E q a) (H r b) = 1) ∧
    score V (fun q r a b => born R (E q a) (H r b)) = 1 := by
  have total (q r) : ∑ a, ∑ b, born R (E q a) (H r b) = 1 := by
    simp_rw [born_sum_right, th r, born_sum_left, te q]
    rw [born, Matrix.one_kronecker_one, Matrix.one_mul, ht, Complex.one_re]
  have win1 (q r) : ∑ a, ∑ b, V q r a b * born R (E q a) (H r b) = 1 := by
    rw [← total q r]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [rule]
    split
    · next e => rw [(h q r a b).2 e,mul_zero]
    · exact one_mul _
  refine ⟨?_,fun q r a b => (h q r a b).1,total,?_,?_,
    fun q r a b => (h q r a b).2,win1,score_one win1⟩
  · intro q r a b
    exact (Complex.nonneg_iff.mp (trace_mul_nonneg
      ((he q a).kronecker (hh r b)) hR)).1
  · intro q r r' a
    rw [born_sum_right,born_sum_right,th,th]
  · intro q q' r b
    rw [born_sum_left,born_sum_left,te,te]

end Abstract

/-- The displayed formula wins on every input. The measurements in the
statement are functions of the local question and answer alone. -/
theorem formula_perfect :
    (∀ s q a, (povm s q a).PosSemidef) ∧
    (∀ s q, ∑ a, povm s q a = 1) ∧
    (∀ s q a i j, ∃ t : ℚ, povm s q a i j = ↑t) ∧
    (∀ q r a b, 0 ≤ born (density (tilesPower 241)) (povm false q a) (povm true r b)) ∧
    (∀ q r a b, ∃ z : ℚ,
      ((povm false q a ⊗ₖ povm true r b) * density (tilesPower 241)).trace = ↑z) ∧
    (∀ q r, ∑ a, ∑ b, born (density (tilesPower 241)) (povm false q a) (povm true r b) = 1) ∧
    (∀ q r r' a,
      ∑ b, born (density (tilesPower 241)) (povm false q a) (povm true r b) =
      ∑ b, born (density (tilesPower 241)) (povm false q a) (povm true r' b)) ∧
    (∀ q q' r b,
      ∑ a, born (density (tilesPower 241)) (povm false q a) (povm true r b) =
      ∑ a, born (density (tilesPower 241)) (povm false q' a) (povm true r b)) ∧
    (∀ q r a b, position q a = position r b →
      born (density (tilesPower 241)) (povm false q a) (povm true r b) = 0) ∧
    (∀ q r, ∑ a, ∑ b, payoff q r a b *
      born (density (tilesPower 241)) (povm false q a) (povm true r b) = 1) ∧
    score payoff (fun q r a b =>
      born (density (tilesPower 241)) (povm false q a) (povm true r b)) = 1 := by
  have : Nonempty Question := has_question
  have alive : Alive (tilesPower 241) := (Tiles.alive.blocks Cell).blocks (Fin 241)
  exact ⟨povm_pos,povm_sum,fun s q a i j => ⟨entries s q a i j,rfl⟩,
    consequences _ (density_psd alive) (density_trace alive)
      position payoff (fun _ _ _ _ => rfl) (povm false) (povm true)
      (povm_pos false) (povm_pos true) (povm_sum false) (povm_sum true) povm_trace⟩

theorem formula_realizes : Realizes (density (tilesPower 241)) := by
  obtain ⟨h,t,r,hn,hz,total,left,right,zero,win1,avg⟩ := formula_perfect
  exact ⟨povm false,povm true,h false,h true,t false,t true,r false,r true,
    hn,hz,total,left,right,zero,win1,avg⟩

/-- A second proof of the separation using the explicit measurement.
The functional on arbitrary complex matrices is the score of this very
measurement, with no assumptions on how the outcomes are grouped. -/
theorem direct_separation :
    (density (tilesPower 241)).PosSemidef ∧ (density (tilesPower 241)).trace = 1 ∧
    ptA (density (tilesPower 241)) = density (tilesPower 241) ∧
    ptB (density (tilesPower 241)) = density (tilesPower 241) ∧
    bell payoff (povm false) (povm true) (density (tilesPower 241)) = 1 ∧
    (∀ R ∈ closure (convexHull ℝ (productStates Local)),
      bell payoff (povm false) (povm true) R ≤ 1 - 1 / (Fintype.card Question : ℝ)^2) ∧
    1 - 1 / (Fintype.card Question : ℝ)^2 < 1 ∧
    density (tilesPower 241) ∉ closure (convexHull ℝ (productStates Local)) ∧
    singlet ∉ closure (filtered (tilesPower 241)) ∧
    ∀ R ∈ closure (filtered (tilesPower 241)), 0 < R.trace.re →
      (singlet * R).trace.re / R.trace.re ≤ 1/2 := by
  have : Nonempty Question := has_question
  have h : Alive (tilesPower 241) := (Tiles.alive.blocks Cell).blocks (Fin 241)
  have pt : PT (tilesPower 241) := (Tiles.pt.blocks Cell).blocks (Fin 241)
  have bound : ∀ R ∈ closure (convexHull ℝ (productStates Local)),
      bell payoff (povm false) (povm true) R ≤ 1 - 1 / (Fintype.card Question : ℝ)^2 :=
    fun _ sep => separable_bound deterministic (povm_pos false) (povm_pos true)
      (povm_sum false) (povm_sum true) sep
  have gap := sub_lt_self (1 : ℝ) strict_gap.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,avg⟩ := formula_perfect
  change bell payoff (povm false) (povm true) (density (tilesPower 241)) = 1 at avg
  refine ⟨density_psd h,density_trace h,ptA_density pt,ptB_density pt,avg,
    bound,gap,?_,no_singlet h pt,fun _ hr => success_fidelity h pt hr⟩
  intro sep
  have le := bound _ sep
  rw [avg] at le
  exact gap.not_ge le

/-- A rational Born trace from a normalized nonnegative table lies
in the unit interval already over ℚ. -/
theorem unit_interval {A : Type} [Fintype A] [Fintype I]
    (R : Matrix (I × I) (I × I) ℂ) (E H : A → Matrix I I ℂ)
    (hn : ∀ x y, 0 ≤ born R (E x) (H y)) (ht : ∑ x, ∑ y, born R (E x) (H y) = 1)
    (a b : A) (hz : ∃ t : ℚ, ((E a ⊗ₖ H b) * R).trace = ↑t) :
    ∃ t : ℚ, t ∈ Set.Icc (0 : ℚ) 1 ∧ ((E a ⊗ₖ H b) * R).trace = ↑t := by
  obtain ⟨t,he⟩ := hz
  have hp := hn a b
  have hu : born R (E a) (H b) ≤ 1 :=
    (single_le_sum (fun y _ => hn a y) (mem_univ b)).trans
      ((single_le_sum (fun x _ => sum_nonneg (fun y _ => hn x y)) (mem_univ a)).trans_eq ht)
  rw [born,he,Complex.ratCast_re] at hp hu
  exact ⟨t,⟨by exact_mod_cast hp,by exact_mod_cast hu⟩,he⟩

/-- The complex Born trace itself is a rational number in the unit interval. -/
theorem formula_probability (q r : Question) (a b : Answer) :
    ∃ t : ℚ, t ∈ Set.Icc (0 : ℚ) 1 ∧
      ((povm false q a ⊗ₖ povm true r b) * density (tilesPower 241)).trace = ↑t := by
  obtain ⟨_,_,_,hn,hz,total,_⟩ := formula_perfect
  exact unit_interval (density (tilesPower 241)) (povm false q) (povm true r)
      (hn q r) (total q r) a b (hz q r a b)

end Direct
end PPTGame
end
