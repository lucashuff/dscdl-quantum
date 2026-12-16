module

public import GaussianActivation.KeyRegister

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


/-- Restrict the label j of a response field to the classical event
"key i, transcript in s". -/
def selectEvent (F : Field d T H) (i : Fin d) (s : Set T) (j : Fin d) : Field d T H :=
  fun k t w => if k = i then s.indicator (fun z => F j z w) t else 0

lemma Observable.select {U : Regular X H} {F : Field d T H} (hf : Observable U F)
    (i : Fin d) {s : Set T} (hs : MeasurableSet s) (j : Fin d) :
    Observable U (selectEvent F i s j) := by
  obtain ⟨c,hc,hb⟩ := hf.bound
  constructor
  · intro k t
    by_cases h : k = i ∧ t ∈ s
    · simpa only [selectEvent,h.1,ite_true,Set.indicator_of_mem h.2] using hf.form j t
    refine ⟨0,fun x w => by simp,fun w => ?_⟩
    by_cases hk : k = i
    · have ht : t ∉ s := fun ht => h ⟨hk,ht⟩
      simp [selectEvent,hk,ht]
    simp [selectEvent,hk]
  · intro k a
    by_cases h : k = i
    · simpa only [selectEvent,h,ite_true] using (hf.weak j a).indicator hs
    simpa only [selectEvent,h,ite_false] using
      (measurable_const : Measurable (fun _ : T => (0 : ℝ)))
  refine ⟨c,hc,fun k t w => ?_⟩
  have hn : 0 ≤ c*‖w‖^2 := by positivity
  by_cases hk : k = i
  · by_cases ht : t ∈ s
    · simpa only [selectEvent,hk,ite_true,Set.indicator_of_mem ht] using hb j t w
    simp [selectEvent,hk,ht,hn]
  simp [selectEvent,hk,hn]

variable [CompleteSpace H]

/-- The protocol-independent simulator matches the receiver for every
vector in the support, with weak measurability on all vectors. -/
theorem Extends.guess (h : Extends X Y f g) (hx : Law X) (hy : Law Y)
    (hv : Purifies R v f) (B : Receiver Y (Fin d) T) (C : Support R.left v) :
    ∃ P : Guess R d T, ∀ i t w, C.unused w = 0 → P.event.actual i t w = B.correct R i t w := by
  obtain ⟨M,hm⟩ := h.simulates hx hy hv C
  choose P hp using fun t => transpose_povm hx hy M (B.read t)
  have hmeas (i : Fin d) (a : H) : Measurable fun t => ((P t).test i).eval a := by
    simp_rw [hp]
    exact B.weak _ (reflected_positive M a) i
  refine ⟨⟨P,hmeas⟩,fun i t w hw => ?_⟩
  change ((P t).test i).eval w = _
  rw [hp,hm _ hw]
  rfl

/-- General public transcripts via the positive expectation itself.
No countability, conditional probability kernel or hidden refinement
is assumed here. A single POVM family suffices for all sender protocols. -/
theorem Extends.register_simulation (h : Extends X Y f g) (hx : Law X) (hy : Law Y)
    (hv : Purifies R v f) (B : Receiver Y (Fin d) T) :
    ∃ P : Guess R d T, ∀ A : Register R.left v d T,
      A.expect P.event.actual = A.success B ∧
      ∀ i s, MeasurableSet s → ∀ j,
        A.expect (selectEvent P.event.actual i s j) =
        A.expect (selectEvent (B.correct R) i s j) := by
  have hl : Purifies R.left v (fun x => f (x,0)) := ⟨hv.unit,fun x => hv.coeff (x,0)⟩
  obtain ⟨C⟩ := hl.support hx
  obtain ⟨P,hp⟩ := h.guess hx hy hv B C
  have he := P.event.actual_obs
  have hb := B.correct_obs R hx hy
  refine ⟨P,fun A => ⟨A.support_eq C he hb hp,?_⟩⟩
  intro i s hs j
  apply A.support_eq C (he.select i hs j) (hb.select i hs j)
  intro k t w hw
  simp only [selectEvent,hp j _ w hw]

theorem Extends.register_bound (h : Extends X Y f g) (hx : Law X) (hy : Law Y)
    (hv : Purifies R v f) (A : Register R.left v d T) (B : Receiver Y (Fin d) T) :
    A.success B ≤ 1 / (d : ℝ) + A.distance := by
  obtain ⟨P,hp⟩ := h.register_simulation hx hy hv B
  exact (hp A).1 ▸ A.guess_bound hv.unit P

end GaussianActivation.OneWay
end
