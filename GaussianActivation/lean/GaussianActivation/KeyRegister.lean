module

public import GaussianActivation.RegisterSupport

@[expose] public section
noncomputable section

namespace GaussianActivation.OneWay
open Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

open MeasureTheory
variable {T : Type} [MeasurableSpace T] {d : ℕ}

variable {X Y : System}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {R : Regular (X.prod Y) H} {v : H} {f : (X.prod Y).V → ℂ}
    {g : ((X.prod Y).prod Y.opp).V → ℂ} {D : Type} [Fintype D]


def Test.actual (P : Test R d T) : Field d T H := fun i t w => (P.ask i t).eval w
def Test.marginal (P : Test R d T) : Field d T H := fun _ t w => ∑ j, (P.ask j t).eval w

lemma Effect.commutes_left (P : Effect R) : Commutes R.left P.op :=
  fun x w => P.local_op (x,0) w

theorem Test.actual_obs (P : Test R d T) : Observable R.left P.actual := by
  refine ⟨fun i t => ⟨(P.ask i t).op,(P.ask i t).commutes_left,fun _ => rfl⟩,P.weak,
    1,zero_le_one,?_⟩
  intro i t w
  obtain ⟨hl,hu⟩ := (P.ask i t).bounds w
  simpa only [actual,abs_of_nonneg hl,one_mul] using hu

theorem Test.marginal_obs (P : Test R d T) : Observable R.left P.marginal := by
  refine ⟨?_,fun _ w => Finset.measurable_fun_sum _ (fun j _ => P.weak j w),
    d,by positivity,?_⟩
  · intro i t
    refine ⟨∑ j, (P.ask j t).op,?_,?_⟩
    · intro x w
      simp only [_root_.sum_apply,map_sum]
      exact Finset.sum_congr rfl fun j _ => (P.ask j t).commutes_left x w
    intro w
    simp only [marginal,Effect.eval,_root_.sum_apply,inner_sum,Complex.re_sum]
  intro i t w
  have hl : 0 ≤ P.marginal i t w :=
    Finset.sum_nonneg fun j _ => ((P.ask j t).bounds w).1
  rw [abs_of_nonneg hl]
  calc
    _ ≤ ∑ _ : Fin d, ‖w‖ ^ 2 := Finset.sum_le_sum fun j _ => ((P.ask j t).bounds w).2
    _ = _ := by simp

def Receiver.correct (R : Regular (X.prod Y) H) (B : Receiver Y (Fin d) T) :
    Field d T H := fun i t => prob R (B.read t) i

theorem Receiver.correct_obs [CompleteSpace H] (R : Regular (X.prod Y) H)
    (hx : Law X) (hy : Law Y) (B : Receiver Y (Fin d) T) :
    Observable R.left (B.correct R) := by
  refine ⟨?_,fun i w => B.weak _ (received_positive hy R w) i,1,zero_le_one,?_⟩
  · intro i t
    obtain ⟨P,hp⟩ := realize_povm hx (direct R hx hy) (B.read t)
    exact ⟨(P.test i).op,(P.test i).local_op,fun w => congrArg Complex.re (hp i w w).symm⟩
  intro i t w
  rw [correct,one_mul,abs_of_nonneg (prob_nn hy R (B.read t) i w)]
  exact prob_le hy _ _ _ _

namespace Register
variable (A : Register R.left v d T)

def success (B : Receiver Y (Fin d) T) := A.expect (B.correct R)
def error (B : Receiver Y (Fin d) T) := 1 - A.success B

/-- The ideal law evaluates the same expectation with the test summed
over a fresh uniform key. In particular the transcript is not averaged
independently of the purifying system. -/
def advantage (P : Test R d T) :=
  A.expect P.actual - (A.expect P.marginal) / (d : ℝ)

def distance := sSup (Set.range A.advantage)

lemma le_unit {F : Field d T H} (hv : ‖v‖ = 1) (hf : Observable R.left F)
    (h : ∀ i t w, F i t w ≤ ‖w‖ ^ 2) : A.expect F ≤ 1 := by
  let I := ContinuousLinearMap.id ℂ H
  have hi : Commutes R.left I := fun _ _ => rfl
  have hh : ∀ i t w, F i t w ≤ fixed d T I i t w := by
    intro i t w
    simpa only [fixed,I,ContinuousLinearMap.id_apply,ip_square,Complex.ofReal_re] using h i t w
  have he := A.mono hf (Observable.const d T hi) hh
  rw [A.unchanged _ hi] at he
  simpa only [I,ContinuousLinearMap.id_apply,ip_square,Complex.ofReal_re,hv,one_pow] using he

lemma success_bounds [CompleteSpace H] (hx : Law X) (hy : Law Y)
    (hv : ‖v‖ = 1) (B : Receiver Y (Fin d) T) :
    0 ≤ A.success B ∧ A.success B ≤ 1 := by
  have hb := B.correct_obs R hx hy
  exact ⟨A.positive hb fun _ _ _ => prob_nn hy _ _ _ _,
    A.le_unit hv hb fun _ _ _ => prob_le hy _ _ _ _⟩

lemma advantage_le (hv : ‖v‖ = 1) (P : Test R d T) : A.advantage P ≤ A.distance := by
  have hb : BddAbove (Set.range A.advantage) := by
    refine ⟨1,?_⟩
    rintro _ ⟨Q,rfl⟩
    have hn := A.positive Q.marginal_obs fun _ t w =>
      Finset.sum_nonneg fun j _ => ((Q.ask j t).bounds w).1
    exact (sub_le_self _ (div_nonneg hn (Nat.cast_nonneg _))).trans
      (A.le_unit hv Q.actual_obs fun i t w => ((Q.ask i t).bounds w).2)
  exact le_csSup hb (Set.mem_range_self P)

theorem distance_le_iff (hv : ‖v‖ = 1) (δ : ℝ) :
    A.distance ≤ δ ↔ ∀ P, A.advantage P ≤ δ := by
  refine ⟨fun h P => (A.advantage_le hv P).trans h,fun h => ?_⟩
  refine csSup_le ⟨_,Set.mem_range_self (Test.none R d T)⟩ ?_
  rintro _ ⟨P,rfl⟩
  exact h P

theorem ideal_guess (hv : ‖v‖ = 1) (P : Guess R d T) :
    A.expect P.event.marginal / (d : ℝ) = 1 / (d : ℝ) := by
  let I := ContinuousLinearMap.id ℂ H
  have he : P.event.marginal = fixed d T I := by
    funext i t w
    refine ((P.povm t).mass w).trans ?_
    simp only [fixed,I,ContinuousLinearMap.id_apply,ip_square,Complex.ofReal_re]
  rw [he,A.unchanged _ (fun _ _ => rfl)]
  simp [I,hv]

theorem guess_bound (hv : ‖v‖ = 1) (P : Guess R d T) :
    A.expect P.event.actual ≤ 1 / (d : ℝ) + A.distance := by
  have h := A.advantage_le hv P.event
  rw [advantage,A.ideal_guess hv] at h
  linarith only [h]

end Register

end GaussianActivation.OneWay
end
