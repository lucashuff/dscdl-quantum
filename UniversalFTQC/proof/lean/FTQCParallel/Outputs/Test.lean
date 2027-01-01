module
public import FTQCParallel.Paths
public import FTQCParallel.Precision

/-! Normalized graph tests in an ambient basis. The embedding and hidden
coordinates are independent of the requested function. -/
@[expose] public section
noncomputable section
namespace FTQC.Outputs
open scoped Classical BigOperators ComplexConjugate
open Finset Matrix

variable {W X Y R B : Type} [Fintype W] [Fintype X] [Fintype Y] [Fintype R] [Fintype B]

def pure (v : W → ℂ) : Mat W := Matrix.of fun p q => v p * conj (v q)

def density (u : W → R → ℂ) : Mat W := ∑ r, pure (fun p => u p r)

def energy (v : W → ℂ) : ℝ := ∑ p, ‖v p‖ ^ 2

def weight (u : W → R → ℂ) : ℝ := ∑ r, energy (fun p => u p r)

def expect (A ρ : Mat W) : ℝ := (∑ p, ∑ q, A q p * ρ p q).re

def Effect (A : Mat W) : Prop := ∀ v, 0 ≤ expect A (pure v) ∧ expect A (pure v) ≤ energy v

def Close (ρ σ : Mat W) (ε : ℝ) : Prop :=
  ∀ A, Effect A → |expect A ρ - expect A σ| ≤ ε

def mix (u : B → W → R → ℂ) : Mat W :=
  (↑(∑ i, weight (u i))⁻¹ : ℂ) • ∑ i, density (u i)

theorem expect_sum (A : Mat W) (ρ : R → Mat W) :
    expect A (∑ r, ρ r) = ∑ r, expect A (ρ r) := by
  simp only [expect, Matrix.sum_apply, mul_sum, ← Complex.re_sum]
  congr 1
  conv_lhs => enter [2,p]; rw [sum_comm]
  rw [sum_comm]

theorem expect_scale (A ρ : Mat W) (a : ℝ) :
    expect A ((a : ℂ) • ρ) = a * expect A ρ := by
  simp only [expect, Matrix.smul_apply, smul_eq_mul, mul_left_comm (A _ _) (a : ℂ),
    ← mul_sum, Complex.re_ofReal_mul]

theorem expect_pure (v u : W → ℂ) :
    expect (pure v) (pure u) = ‖∑ p, conj (v p) * u p‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
    ← Complex.mul_conj, map_sum, sum_mul]
  unfold expect
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [pure,Matrix.of_apply,map_mul,starRingEnd_self_apply]
  ring

theorem pure_effect (v : W → ℂ) (hv : energy v = 1) : Effect (pure v) := by
  intro u
  rw [expect_pure]
  refine ⟨sq_nonneg _, (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_⟩
  simp only [norm_mul,Complex.norm_conj]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun p => ‖v p‖) (fun p => ‖u p‖)
  exact h.trans (by change energy v * energy u ≤ _; rw [hv,one_mul])

theorem self_pass (v : W → ℂ) (hv : energy v = 1) : expect (pure v) (pure v) = 1 := by
  rw [expect_pure]
  have h : (∑ p, conj (v p) * v p) = (energy v : ℂ) := by
    simp [energy, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h,hv]
  simp

def amp (X : Type) [Fintype X] : ℝ := (Real.sqrt (Fintype.card X))⁻¹

theorem amp_sq : amp X ^ 2 = (Fintype.card X : ℝ)⁻¹ := by
  rw [amp, inv_pow, Real.sq_sqrt (by positivity)]

def graph (e : X × Y ↪ W) (f : X → Y) (w : W) : ℂ :=
  ∑ x, if w = e (x,f x) then (amp X : ℂ) else 0

omit [Fintype W] [Fintype Y] in
theorem graph_apply (e : X × Y ↪ W) (f : X → Y) (x : X) (y : Y) :
    graph e f (e (x,y)) = if y = f x then (amp X : ℂ) else 0 := by
  simp [graph, ite_and]

omit [Fintype Y] in
theorem graph_dot (e : X × Y ↪ W) (f : X → Y) (v : W → ℂ) :
    (∑ w, conj (graph e f w) * v w) = (amp X : ℂ) * ∑ x, v (e (x,f x)) := by
  simp only [graph,map_sum,sum_mul]
  rw [sum_comm]
  simp [mul_sum,apply_ite (starRingEnd ℂ),ite_mul]

omit [Fintype Y] in
theorem graph_unit [Nonempty X] (e : X × Y ↪ W) (f : X → Y) :
    energy (graph e f) = 1 := by
  have d := graph_dot e f (graph e f)
  have k : (∑ p, conj (graph e f p) * graph e f p) = (energy (graph e f) : ℂ) := by
    simp [energy, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [k] at d
  simp only [graph_apply,ite_true,sum_const,card_univ,nsmul_eq_mul] at d
  apply Complex.ofReal_injective
  rw [d, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [mul_left_comm,← sq,amp_sq,mul_inv_cancel₀ (by positivity)]

def project (e : X × Y ↪ W) (u : W → R → ℂ) : Capacity.Vec X Y (R × Bool) :=
  fun x y r => if r.2 then (u (e (x,y)) r.1).im else (u (e (x,y)) r.1).re

theorem weight_nonneg (u : W → R → ℂ) : 0 ≤ weight u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem project_mass (e : X × Y ↪ W) (u : W → R → ℂ) :
    Capacity.mass (project e u) ≤ weight u := by
  have a (z : ℂ) : z.re^2 + z.im^2 = ‖z‖^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,sq,sq]
  simp only [Capacity.mass, Capacity.sq, Fintype.sum_prod_type, Fintype.sum_bool,
    project, Bool.false_eq_true, ite_false, ite_true]
  simp_rw [add_comm (_ ^ 2 : ℝ) (_ ^ 2 : ℝ), a]
  unfold weight energy
  rw [sum_comm (f := fun r p => ‖u p r‖ ^ 2)]
  refine le_trans (b:=∑ p ∈ univ.map e, ∑ r, ‖u p r‖ ^ 2) ?_
    (sum_le_univ_sum_of_nonneg fun _ => sum_nonneg fun _ _ => sq_nonneg _)
  rw [sum_map,Fintype.sum_prod_type]


omit [Fintype Y] in
theorem acceptance [Nonempty X] (e : X × Y ↪ W) (f : X → Y) (u : W → R → ℂ) :
    expect (pure (graph e f)) (density u) =
      Capacity.score f (project e u) / (Fintype.card X : ℝ) := by
  rw [density,expect_sum,Capacity.score,Fintype.sum_prod_type,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [expect_pure,graph_dot,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    amp_sq,Fintype.sum_bool]
  simp only [project, Bool.false_eq_true,ite_true,ite_false, ← Complex.im_sum,
    ← Complex.re_sum]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem score_zero {v : Capacity.Vec X Y R} (f : X → Y) (h : Capacity.mass v = 0) :
    Capacity.score f v = 0 := by
  have z (x : X) (y : Y) (r : R) : v x y r = 0 := by
    apply sq_eq_zero_iff.mp
    apply le_antisymm _ (sq_nonneg _)
    rw [← h]
    exact (single_le_sum (f:=fun j => v x y j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ r)).trans
      ((single_le_sum (f:=fun j => Capacity.sq (v x j))
        (fun _ _ => Capacity.sq_pos _) (mem_univ y)).trans
      (single_le_sum (f:=fun i => ∑ j, Capacity.sq (v i j))
        (fun _ _ => sum_nonneg fun _ _ => Capacity.sq_pos _) (mem_univ x)))
  simp [Capacity.score,z]

theorem project_pass [Nonempty X] (e : X × Y ↪ W) (f : X → Y) (u : W → R → ℂ) :
    expect (pure (graph e f)) (density u) =
      Capacity.mass (project e u) * Capacity.prob f (project e u) := by
  rw [acceptance, Capacity.prob]
  rcases (Capacity.mass_pos (project e u)).eq_or_lt with h|h
  · rw [score_zero f h.symm, ← h]; simp
  field_simp

theorem pass_le [Nonempty X] (e : X × Y ↪ W) (f : X → Y) (u : W → R → ℂ) :
    expect (pure (graph e f)) (density u) ≤ weight u * Capacity.prob f (project e u) := by
  rw [project_pass]
  exact mul_le_mul_of_nonneg_right (project_mass _ _) (Capacity.bounds _ _).1

variable {ε : ℝ}

theorem close_pass {ρ : Mat W} {v : W → ℂ} (hv : energy v = 1)
    (h : Close ρ (pure v) ε) : 1 - ε ≤ expect (pure v) ρ := by
  have k := (abs_le.mp (h _ (pure_effect v hv))).1
  rw [self_pass v hv] at k
  linarith

theorem close_prob [Nonempty X] (e : X × Y ↪ W) (f : X → Y) (u : W → R → ℂ)
    (hu : weight u = 1) (h : Close (density u) (pure (graph e f)) ε) :
    1 - ε ≤ Capacity.prob f (project e u) := by
  have k := (close_pass (graph_unit e f) h).trans (pass_le e f u)
  rwa [hu,one_mul] at k

theorem success_weight [Nonempty X] (e : X × Y ↪ W) (f : X → Y) (u : B → W → R → ℂ)
    (pos : 0 < ∑ i, weight (u i)) (h : Close (mix u) (pure (graph e f)) ε) :
    (1 - ε) * (∑ i, weight (u i)) ≤ ∑ i, weight (u i) * Capacity.prob f (project e (u i)) := by
  have k := close_pass (graph_unit e f) h
  rw [mix,expect_scale,expect_sum,← div_eq_inv_mul] at k
  exact ((le_div_iff₀ pos).mp k).trans (sum_le_sum fun _ _ => pass_le _ _ _)

end FTQC.Outputs
end
