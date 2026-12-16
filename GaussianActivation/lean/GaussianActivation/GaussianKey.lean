module

public import GaussianActivation.OneWayRate

@[expose] public section
noncomputable section

namespace GaussianActivation.OneWay
open Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace PPTState

open Filter
open scoped Topology ENNReal

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (S : PPTState A B) {I J : Type} [Fintype I] [Fintype J] (e : I → A) (u : J → B)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {v : H} {T : Type} [MeasurableSpace T]

/-- Proposition 2.1, A to B, exact guessing form on any number of copies. -/
theorem forward_success (n d : ℕ)
    {R : Regular ((copies (modes e) n).prod (copies (modes u) n)) H}
    (hv : Purifies R v (iid (modes e) (modes u) S.pair n))
    (L : Register R.left v d T) (M : Receiver (copies (modes u) n) (Fin d) T) :
    L.success M ≤ 1 / (d : ℝ) + L.distance := by
  obtain ⟨_,he⟩ := S.block_extension e u n
  exact he.register_bound (copies_law (modes_law e) n) (copies_law (modes_law u) n) hv L M

/-- Proposition 2.1, B to A, for the very same input state. -/
theorem reverse_success (n d : ℕ)
    {R : Regular ((copies (modes u) n).prod (copies (modes e) n)) H}
    (hv : Purifies R v (iid (modes u) (modes e) (fun p => S.pair (p.2,p.1)) n))
    (L : Register R.left v d T) (M : Receiver (copies (modes e) n) (Fin d) T) :
    L.success M ≤ 1 / (d : ℝ) + L.distance :=
  S.swap.forward_success u e n d hv L M

theorem forward_bound {n d : ℕ} {ε δ : ℝ}
    (h : Attains (modes e) (modes u) S.pair n d ε δ) :
    1 - ε ≤ 1 / (d : ℝ) + δ := by
  obtain ⟨_,he⟩ := S.block_extension e u n
  exact h.bound (modes_law e) (modes_law u) he

theorem reverse_bound {n d : ℕ} {ε δ : ℝ}
    (h : Attains (modes u) (modes e) (fun p => S.pair (p.2,p.1)) n d ε δ) :
    1 - ε ≤ 1 / (d : ℝ) + δ :=
  S.swap.forward_bound u e h

theorem forward_eventually_one (n d : ℕ → ℕ) (ε δ : ℕ → ℝ)
    (h : ∀ i, Attains (modes e) (modes u) S.pair (n i) (d i) (ε i) (δ i))
    (hε : Tendsto ε atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ i in atTop, d i = 1 :=
  vanishing (fun i => (h i).1) (fun i => S.forward_bound e u (h i)) hε hδ

theorem reverse_eventually_one (n d : ℕ → ℕ) (ε δ : ℕ → ℝ)
    (h : ∀ i, Attains (modes u) (modes e) (fun p => S.pair (p.2,p.1))
      (n i) (d i) (ε i) (δ i))
    (hε : Tendsto ε atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ i in atTop, d i = 1 :=
  S.swap.forward_eventually_one u e n d ε δ h hε hδ

theorem forward_zero : keyRate (modes e) (modes u) S.pair = 0 :=
  zero_of_eventually_one (S.forward_eventually_one e u)

theorem reverse_zero : keyRate (modes u) (modes e) (fun p => S.pair (p.2,p.1)) = 0 :=
  zero_of_eventually_one (S.reverse_eventually_one e u)

/-- One-way distillable key vanishes separately in both directions.
The two rates allow unrelated protocols, transcript spaces and purifications. -/
theorem one_way_zero :
    keyRate (modes e) (modes u) S.pair = 0 ∧
    keyRate (modes u) (modes e) (fun p => S.pair (p.2,p.1)) = 0 :=
  ⟨S.forward_zero e u,S.reverse_zero e u⟩

end PPTState

end GaussianActivation.OneWay
end
