module

public import UnitaryCapacity.GenerationCapacity

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Dimension bounds with the squared Bell-overlap convention. Transmission
gives the square of the input/message dimension ratio. Arbitrary
preparation gives the ratio itself. -/
namespace UnitaryCapacity.Bottleneck
open Operators Channel Spectral Stationary Exchange Coding Additivity Operational
open Filter Topology
open scoped ComplexOrder

variable {A B M E F G : Type} [Fintype A] [Fintype B] [Fintype M]
    [Fintype E] [Fintype F] [Fintype G] [DecidableEq A] [DecidableEq B] [DecidableEq M]

omit [DecidableEq A] in
theorem trace_bound {C : F → Matrix A M ℂ} (hc : ∑ i,(C i)ᴴ*C i=1)
    (T : Matrix M A ℂ) :
    (∑ i,Complex.normSq (T*C i).trace) ≤ (Fintype.card A:ℝ)*hsSq T := by
  rw [← kraus_total hc T,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Matrix.trace_mul_comm]
  exact trace_sq _

theorem transmission {K : E → Matrix B A ℂ} {C : F → Matrix A M ℂ}
    {D : G → Matrix M B ℂ}
    (ht : ∑ e,(K e)ᴴ*K e=1) (hc : ∑ i,(C i)ᴴ*C i=1)
    (hd : ∑ j,(D j)ᴴ*D j=1) :
    fidelity K C D ≤ ((Fintype.card A:ℝ)/Fintype.card M)^2 := by
  rw [fidelity,div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ e,∑ j,(Fintype.card A:ℝ)*hsSq (D j*K e) := by
      refine Finset.sum_le_sum fun e _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ => trace_bound hc (D j*K e)
    _ = _ := by
      simp only [← Finset.mul_sum,kraus_total hd,tp_mass ht,sq]

theorem preparation [Nonempty A] [Nonempty M]
    {K : E → Matrix B A ℂ} {D : G → Matrix M B ℂ}
    (ht : ∑ e,(K e)ᴴ*K e=1) (hd : ∑ j,(D j)ᴴ*D j=1)
    {X : Matrix (A × M) (A × M) ℂ} (hx : X.PosSemidef) (htr : X.trace=1) :
    (bell M*recv (amp D M) (recv (amp K M) X)).trace.re ≤
      (Fintype.card A:ℝ)/Fintype.card M :=
  Generation.mixed ht hd (by positivity) (fun _ hc => transmission ht hc hd) hx htr

variable [Nonempty A] {K : E → Matrix A A ℂ}

theorem powers (ht : ∑ e,(K e)ᴴ*K e=1) {g : ℝ} (n k : ℕ) (hk : 0 < k)
    (hr : (n:ℝ)*(Real.log (Fintype.card A)+g) ≤ Real.log k) :
    (∀ u : ℝ,feasible (power K n) k u → u ≤ Real.exp (-((n:ℝ)*(2*g)))) ∧
      ∀ u : ℝ,GenerationCapacity.generates (power K n) k u → u ≤ Real.exp (-((n:ℝ)*g)) := by
  let : NeZero k := ⟨hk.ne'⟩
  have h : (Fintype.card (Fin n → A):ℝ)/Fintype.card (Fin k) ≤ Real.exp (-((n:ℝ)*g)) := by
    have ha : 0 < (Fintype.card A:ℝ) := by positivity
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,
      ← Real.exp_log (pow_pos ha n),← Real.exp_log (by positivity : 0 < (k:ℝ)),
      ← Real.exp_sub,Real.exp_le_exp,Real.log_pow]
    linarith
  have ht' : ∑ e,(power K n e)ᴴ*power K n e=1 := prodK_tp (fun _ => ht)
  constructor
  · rintro u ⟨f,h',C,D,hC,hD,hu⟩
    refine (hu.trans (transmission ht' hC hD)).trans ?_
    rw [show -((n:ℝ)*(2*g))=2*(-((n:ℝ)*g)) by ring,two_mul,Real.exp_add,← sq]
    exact pow_le_pow_left₀ (by positivity) h _
  rintro u ⟨f,D,X,hD,hx,htr,hu⟩
  exact (hu.trans (preparation ht' hD hx htr)).trans h

theorem capacity_le (ht : ∑ e,(K e)ᴴ*K e=1) :
    capacity K ≤ Real.log (Fintype.card A) := by
  refine csSup_le ⟨0,zero_achievable ht⟩ ?_
  intro R hR
  exact achievable_le (fun g hg => ⟨2*g,by positivity,Eventually.of_forall
    fun n k hk hr => (powers ht n k hk hr).1⟩) hR

end UnitaryCapacity.Bottleneck

