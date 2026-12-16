module

public import GaussianActivation.KeyMeasurement

@[expose] public section
noncomputable section

namespace GaussianActivation.OneWay
open Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {X Y : System}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {R : Regular (X.prod Y) H} {v : H} {f : (X.prod Y).V → ℂ}
    {g : ((X.prod Y).prod Y.opp).V → ℂ} {D : Type} [Fintype D]

def received (R : Regular (X.prod Y) H) (w : H) (y : Y.V) :=
  ⟪w,R.right.W y w⟫_ℂ

def prob (R : Regular (X.prod Y) H) (B : Decoder Y D) (j : D) (w : H) :=
  (B.read (received R w) j j).re

theorem received_positive (hy : Law Y) (R : Regular (X.prod Y) H) (w : H) :
    PositiveState Y (received R w) := R.right.normal hy (fun _ : Unit => w)

lemma prob_nn (hy : Law Y) (R : Regular (X.prod Y) H)
    (B : Decoder Y D) (j : D) (w : H) : 0 ≤ prob R B j w :=
  (Complex.nonneg_iff.mp ((B.pos (received_positive hy R w)).diag_nonneg (i := ((),j)))).1

lemma prob_mass (R : Regular (X.prod Y) H) (B : Decoder Y D) (w : H) :
    ∑ j, prob R B j w = ‖w‖ ^ 2 := by
  simp only [prob,← Complex.re_sum,B.tp,received,R.right.zero,ip_square,Complex.ofReal_re]

lemma prob_le (hy : Law Y) (R : Regular (X.prod Y) H)
    (B : Decoder Y D) (j : D) (w : H) : prob R B j w ≤ ‖w‖ ^ 2 :=
  (Finset.single_le_sum (f := fun i => prob R B i w)
    (fun i _ => prob_nn hy R B i w) (Finset.mem_univ j)).trans_eq (prob_mass R B w)

def reflected (M : Simulator R Y.opp) (w : H) (y : Y.V) :=
  ⟪w,M.obs (-y) w⟫_ℂ

lemma reflected_positive (M : Simulator R Y.opp) (w : H) :
    PositiveState Y (reflected M w) :=
  (M.cp (fun _ : Unit => w)).reverse

/-- The same simulator works on the full support left by local
operations on the sender, before any key or public labels are read. -/
theorem Extends.simulates [CompleteSpace H] (h : Extends X Y f g)
    (hx : Law X) (hy : Law Y) (hv : Purifies R v f) (C : Support R.left v) :
    ∃ M : Simulator R Y.opp, ∀ w, C.unused w = 0 → reflected M w = received R w := by
  have hf : (fun z : (X.prod Y).V => g (z,0)) = f := funext fun z => h.left _ _
  have hv' : Purifies R v (fun z => g (z,0)) := hf.symm ▸ hv
  have hz : Law Y.opp := hy.twist true
  obtain ⟨M,hm⟩ := h.state.simulator (hx.prod hy) hz hv'
  refine ⟨M,?_⟩
  intro w hw
  funext y
  have hp : Commutes R.left (M.obs (-y)) := fun x b => M.commutes (x,0) (-y) b
  have hq : Commutes R.left (R.right.W y).toContinuousLinearMap :=
    fun x b => R.commute hx hy x y b
  refine C.unique _ _ hp hq ?_ w w hw hw
  intro x
  change ⟪v,R.W (x,0) (M.obs (-y) v)⟫_ℂ = ⟪v,R.left.W x (R.right.W y v)⟫_ℂ
  refine (hm (x,0) (-y)).trans ?_
  refine (h.right x (-y)).trans ?_
  rw [regular_pair R hx hy]
  exact (congrArg (fun z : Y.V => f (x,z)) (neg_neg y)).trans (hv.coeff _).symm

/-- Full transpose of each decoder on the simulated system, including
the normalization on unused multiplicities of the purification. -/
theorem transpose_povm [CompleteSpace H] (hx : Law X) (hy : Law Y)
    (M : Simulator R Y.opp) (B : Decoder Y D) :
    ∃ P : POVM R D, ∀ j w, (P.test j).eval w = (B.read (reflected M w) j j).re := by
  obtain ⟨P,hp⟩ := realize_povm (hx.prod hy) M B.transpose
  exact ⟨P,fun j w => congrArg Complex.re (hp j w w)⟩

theorem Extends.measurements [CompleteSpace H] (h : Extends X Y f g)
    (hx : Law X) (hy : Law Y) (hv : Purifies R v f) (C : Support R.left v)
    {T : Type} (B : T → Decoder Y D) :
    ∃ P : T → POVM R D, ∀ w, C.unused w = 0 →
      ∀ t j, ((P t).test j).eval w = prob R (B t) j w := by
  obtain ⟨M,hm⟩ := h.simulates hx hy hv C
  choose P hp using fun t => transpose_povm hx hy M (B t)
  refine ⟨P,fun w hw t j => ?_⟩
  rw [hp,hm w hw]
  rfl

end GaussianActivation.OneWay
end
