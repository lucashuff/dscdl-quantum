module

public import GaussianActivation.GaussianKey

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


namespace Effect
def yes (R : Regular X H) : Effect R where
  op := ContinuousLinearMap.id ℂ H
  local_op _ _ := rfl
  nonneg _ := by simp
  bounded _ := le_rfl
end Effect

def publicGuess (R : Regular (X.prod Y) H) (k : T → Fin d)
    (hk : ∀ i, MeasurableSet {t | k t = i}) : Guess R d T where
  povm t := {
    test i := if k t = i then Effect.yes R else Effect.none R
    total a b := by
      rw [Finset.sum_eq_single (k t)]
      · simp [Effect.yes]
      · intro j _ hj
        simp [Ne.symm hj,Effect.none]
      simp }
  weak i a := by
    have he : (fun t => (if k t = i then Effect.yes R else Effect.none R).eval a) =
        {t | k t = i}.indicator (fun _ => ‖a‖ ^ 2) := by
      funext t
      by_cases h : k t = i <;> simp [h,Effect.eval,Effect.yes,Effect.none,Set.indicator]
      rw [← Complex.ofReal_pow,Complex.ofReal_re]
    exact he.symm ▸ measurable_const.indicator (hk i)

theorem Register.public_key (A : Register R.left v d T) (hv : ‖v‖ = 1)
    (k : T → Fin d) (hk : ∀ i, MeasurableSet {t | k t = i})
    (hp : A.expect (fun i t w => if k t = i then ‖w‖ ^ 2 else 0) = 1) :
    A.distance = 1 - 1 / (d : ℝ) := by
  apply A.disclosed hv (publicGuess R k hk)
  have he : (publicGuess R k hk).event.actual =
      fun i t w => if k t = i then ‖w‖ ^ 2 else 0 := by
    funext i t w
    by_cases h : k t = i <;>
      simp [Test.actual,Guess.event,publicGuess,h,Effect.eval,Effect.yes,Effect.none]
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
  rw [he,hp]

/-- The sender does nothing to the state and always reports the same
symbol. Distinguishability is nonzero as soon as the alphabet is nontrivial. -/
def deterministic (U : Regular X H) (v : H) (i : Fin d) : Register U v d Unit where
  expect F := F i () v
  positive _ h := h _ _ _
  sub _ _ := rfl
  scale _ _ := rfl
  unchanged _ _ := rfl

lemma constant_distance (R : Regular (X.prod Y) H) (hv : ‖v‖ = 1) (i : Fin d) :
    (deterministic R.left v i).distance = 1 - 1 / (d : ℝ) := by
  apply Register.public_key _ hv (fun _ => i)
  · intro j
    by_cases h : i = j <;> simp [h]
  simp [deterministic,hv]

def silent (Y : System) : Receiver Y (Fin 1) Unit where
  read _ := (discard Y).relabel (Equiv.ofUnique _ _)
  weak _ _ _ := measurable_const

/-- A genuine one-symbol experiment on any normalized physical block. -/
theorem trivial_attains (hx : Law X) (hy : Law Y) (n : ℕ)
    (h : State ((copies X n).prod (copies Y n)) (iid X Y f n)) :
    Attains X Y f n 1 0 0 := by
  obtain ⟨K,_,_,_,S,w,hw⟩ := h.purifies ((copies_law hx n).prod (copies_law hy n))
  let A := deterministic S.left w (0 : Fin 1)
  refine ⟨by decide,K,inferInstance,inferInstance,inferInstance,S,w,Unit,inferInstance,
    A,silent _,hw,?_,(A.one_symbol hw.unit rfl).le⟩
  have he : A.success (silent _) = (⟪w,S.right.W 0 w⟫_ℂ).re := rfl
  rw [Register.error,he,S.right.zero,ip_square,Complex.ofReal_re,hw.unit,one_pow,sub_self]

open Filter

theorem zero_achieves (hx : Law X) (hy : Law Y)
    (h : ∀ n, State ((copies X n).prod (copies Y n)) (iid X Y f n)) :
    Achieves X Y f 0 := by
  refine ⟨id,fun _ => 1,fun _ => 0,fun _ => 0,tendsto_id,
    fun i => trivial_attains hx hy i (h i),tendsto_const_nhds,tendsto_const_nhds,?_⟩
  simp [bitsPerCopy]

namespace PPTState

open Filter
open scoped Topology ENNReal

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (S : PPTState A B) {I J : Type} [Fintype I] [Fintype J] (e : I → A) (u : J → B)

theorem nonvacuous :
    Achieves (modes e) (modes u) S.pair 0 ∧
    Achieves (modes u) (modes e) (fun p => S.pair (p.2,p.1)) 0 := by
  constructor
  · refine zero_achieves (modes_law e) (modes_law u) fun n => ?_
    obtain ⟨_,he⟩ := S.block_extension e u n
    exact he.marginal
  refine zero_achieves (modes_law u) (modes_law e) fun n => ?_
  obtain ⟨_,he⟩ := S.reverse_extension e u n
  exact he.marginal

end PPTState

end GaussianActivation.OneWay
end
