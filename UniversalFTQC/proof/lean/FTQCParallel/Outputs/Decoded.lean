module
public import FTQCParallel.Outputs.Hardware
public import FTQCParallel.Outputs.Distance
public import FTQCParallel.Outputs.Precision

/-! Matrix semantics of the two fixed readouts. The first half of the
entangled input stays at the tester throughout. -/
@[expose] public section
noncomputable section
namespace FTQC.Outputs
open Matrix Finset Flagship Flagship.Converse
open scoped Classical BigOperators Kronecker ComplexConjugate ComplexOrder
variable {W X R : Type} [Fintype W] [Fintype X] [Fintype R] {L n : ℕ}

omit [Fintype X] in
theorem act_pure (K : Op X W) (v : W → ℂ) :
    act K (pure v) = pure (fun x => ∑ w, K x w * v w) := by
  ext i j
  simp only [act_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    pure,of_apply,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun w _ => sum_congr rfl fun z _ => ?_
  ring

theorem choi_action [DecidableEq W] (K : Mat W) :
    act ((1 : Mat W) ⊗ₖ K) (pure (choi 1)) = pure (choi K) := by
  rw [act_pure]
  congr 1
  funext p
  simp [choi, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite, mul_comm]

theorem bell_unit [Nonempty W] [DecidableEq W] : energy (choi (1 : Mat W)) = 1 := by
  have a : wire (id : W → W) = 1 := by ext; simp [wire,Matrix.one_apply]
  rw [← a,choi_wire]
  exact graph_unit _ _

/-- Matrix equality also gives the action on any entangled spectator. -/
theorem spectator [DecidableEq W] [DecidableEq R] (g : W → W) (K : Mat W)
    (h : K = wire g) (v : W × R → ℂ) :
    act (K ⊗ₖ (1 : Mat R)) (pure v) =
      pure (fun p => ∑ x, if p.1 = g x then v (x,p.2) else 0) := by
  rw [h,act_pure]
  congr 1
  funext p
  simp [wire,Fintype.sum_prod_type, Matrix.one_apply, ite_mul]

theorem decoded_map (M : Installation L n) (K : Mat (Bits n × Unit)) (ρ : Mat (Bits L)) :
    M.output (discard Unit (act K (act (pre M) ρ))) =
      ∑ j : Ends M, act (decoded M K j) ρ := by
  rw [after]
  simp only [decoded,act_mul]

theorem state_decoded (M : Installation L n) (K : Mat (Bits n × Unit)) :
    density (stateOut M K) =
      M.output (discard Unit (act K (act (pre M) (Matrix.single 0 0 1)))) := by
  rw [decoded_map,density]
  refine sum_congr rfl fun j _ => ?_
  ext i q
  rw [on_unit]
  rfl

theorem channel_decoded (M : Installation L n) (K : Mat (Bits n × Unit)) :
    density (channelOut M K) =
      ∑ j : Ends M, act ((1 : Mat (Bits L)) ⊗ₖ decoded M K j) (pure (choi 1)) := by
  simp only [choi_action,density,channelOut]

/-- A conditional state, including the zero-weight constituents, has a
Hermitian difference from every pure target. -/
theorem mix_hermitian (u : R → W → X → ℂ) : (mix u).IsHermitian := by
  have h (i : R) : (density (u i))ᴴ = density (u i) := (density_psd _).1
  change (mix u)ᴴ = mix u
  simp only [mix,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,conjTranspose_sum,h]

omit [Fintype W] in
theorem pure_hermitian (v : W → ℂ) : (pure v).IsHermitian := by
  change (pure v)ᴴ = pure v
  ext p q
  simp [pure,mul_comm]

theorem conditional_metric [DecidableEq W] (u : R → W → X → ℂ) (pos : 0 < ∑ i, weight (u i))
    (v : W → ℂ) (one : energy v = 1) (ε : ℝ) :
    Close (mix u) (pure v) ε ↔
      halfTrace ((mix_hermitian u).sub (pure_hermitian v)) ≤ ε :=
  close_iff_trace _ (by rw [trace_mix _ pos,trace_pure,one,Complex.ofReal_one])

theorem mass_trace (K : Mat W) :
    (Precision.mass K : ℂ) = (Kᴴ * K).trace := by
  simp [Precision.mass,Fintype.sum_prod_type,Matrix.trace,Matrix.mul_apply,
    mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq]

variable [Nonempty W] [DecidableEq W]

theorem complete_choi {F : R → Mat W} (tp : Complete F) :
    (∑ i, pure (choi (F i))).trace = 1 := by
  rw [Matrix.trace_sum]
  simp_rw [choi_trace,Complex.ofReal_div,mass_trace,div_eq_mul_inv]
  rw [← sum_mul,← Matrix.trace_sum]
  rw [show ∑ i, (F i)ᴴ * F i = 1 from tp,Matrix.trace_one,Complex.ofReal_natCast]
  exact mul_inv_cancel₀ (by exact_mod_cast (Fintype.card_pos (α:=W)).ne')

theorem unitary_choi {U : Mat W} (iso : U * Uᴴ = 1) : (pure (choi U)).trace = 1 := by
  rw [choi_trace,Complex.ofReal_div,mass_trace,Matrix.trace_mul_comm,iso, Matrix.trace_one,
    Complex.ofReal_natCast]
  exact div_self (by exact_mod_cast (Fintype.card_pos (α:=W)).ne')

omit [Nonempty W] [DecidableEq W] in
theorem choi_difference (F : R → Mat W) (U : Mat W) :
    ((∑ i, pure (choi (F i))) - pure (choi U)).IsHermitian := by
  refine Matrix.IsHermitian.sub ?_ (pure_hermitian _)
  exact (density_psd (fun p i => choi (F i) p)).1

/-- Direct route from normalized spectral error for a TP family and a
unitary target to the existing F predicate. -/
theorem F_close {F : R → Mat W} {U : Mat W} (tp : Complete F) (iso : U * Uᴴ = 1)
    (error : halfTrace (choi_difference F U) ≤ 1/16) :
    Precision.Close F U :=
  precision_of_trace F U (complete_choi tp) (unitary_choi iso) _ error

end FTQC.Outputs
end
