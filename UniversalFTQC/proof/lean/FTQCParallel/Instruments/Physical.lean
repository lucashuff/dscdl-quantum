module
public import FTQCParallel.Instruments.Bounds
public import FTQCParallel.Outputs.Metric

@[expose] public section
noncomputable section
namespace FTQC.Instruments
open Matrix
open scoped Classical BigOperators ComplexConjugate ComplexOrder
open Finset FTQC.Outputs FTQCParallel.Entropy

variable {n q r L A p k d S C : ℕ} {W X Y H R T : Type}
  [Fintype W] [Fintype X] [Fintype Y] [Fintype R] [Fintype T] {ε : ℝ}

/-- The same linear readout for every program, time and report.
An accessible reference can pass through unchanged in this map. -/
abbrev Readout (n q : ℕ) (H W R : Type) := Ket n q H →ₗ[ℝ] W → R → ℂ

def projected (e : X × Y ↪ W) (D : Readout n q H W R) : Test n q H X Y (R × Bool) where
  toFun u := Outputs.project e (D u)
  map_add' := by
    intro u v
    funext x y b
    rcases b with ⟨i,_|_⟩ <;> simp [Outputs.project]
  map_smul' := by
    intro c u
    funext x y b
    rcases b with ⟨i,_|_⟩ <;> simp [Outputs.project, Complex.real_smul]

def output (v : Ket n q H) (D : Readout n q H W R) (P : Plan n q r) (i : P.Leaf) :=
  D (P.branch v i)

def weights (v : Ket n q H) (D : Readout n q H W R) (P : Plan n q r) (i : P.Leaf) :=
  Outputs.weight (output v D P i)

/-- Rejection and zero-weight branches have no bearing on this maximum. -/
def operations (v : Ket n q H) (D : Readout n q H W R) (P : Plan n q r) :=
  longest P (weights v D P)

theorem trace_mix {B : Type} [Fintype B] (u : B → W → R → ℂ)
    (live : 0 < ∑ i, Outputs.weight (u i)) : (mix u).trace = 1 := by
  rw [mix, Matrix.trace_smul, Matrix.trace_sum]
  simp only [trace_density, ← Complex.ofReal_sum, smul_eq_mul]
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ live.ne', Complex.ofReal_one]

theorem hermitian_error {B : Type} [Fintype B] (u : B → W → R → ℂ) (v : W → ℂ) :
    (mix u - Outputs.pure v).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [mix, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hp : (Outputs.pure v)ᴴ = Outputs.pure v := by
    ext i j
    simp [Outputs.pure, mul_comm]
  simp only [hp, Complex.star_def, Complex.conj_ofReal, (density_psd _).1.eq]

/-- Trace error on the normalized success mixture, in the full output space.
For channels W includes the reference from the fixed Choi input. -/
def accurate (v : Ket n q H) (D : Readout n q H W R) (P : Plan n q r)
    (goal : W → ℂ) (ε : ℝ) :=
  0 < ∑ i, weights v D P i ∧ halfTrace (hermitian_error (output v D P) goal) ≤ ε

theorem accurate_close {v : Ket n q H} {D : Readout n q H W R} {P : Plan n q r}
    {goal : W → ℂ} (unit : energy goal = 1) (h : accurate v D P goal ε) :
    Close (mix (output v D P)) (Outputs.pure goal) ε := by
  apply trace_to_close _ _ h.2
  rw [trace_mix _ h.1, trace_pure, unit, Complex.ofReal_one]

theorem longer [Nonempty X] {F : T → X → Y} {t : T} {v : Ket n q H}
    {D : Readout n q H W R} {e : X × Y ↪ W} (P : Plan n q r)
    (eta : Capacity.tol p ≤ 1-ε)
    (h : accurate v D P (graph e (F t)) ε)
    (hard : t ∉ easy r (cutoff L k A q r) v (projected e D) F (Capacity.tol p)) :
    cutoff L k A q r < operations v D P := by
  have pass := success_weight e (F t) (output v D P) h.1
    (accurate_close (graph_unit e _) h)
  exact long_path hard P (weights v D P) (fun _ => weight_nonneg _) h.1
    ((mul_le_mul_of_nonneg_right eta h.1.le).trans pass)

/-- A single exceptional set excludes *all* successful short programs for
this fixed interface. The same set gives the polynomial-range consequence. -/
def Hard (L d S C A q r : ℕ) (ε : ℝ)
    (v : Ket n q H) (D : Readout n q H W R) (goal : W → ℂ) :=
  ∀ P : Plan n q r, accurate v D P goal ε →
    let g := operations v D P
    min (d*L*Nat.log 2 L) S ≤ (C*coefficient A q r)*(g*Nat.log 2 (2+L*g)) ∧
    ∀ a : ℕ, 2^(2*(a+2)) ≤ L → d ≤ L^a →
      d*L ≤ (1 + C*coefficient A q r*(2*(a+3)))*g

theorem outside [Nonempty X] {F : T → X → Y} {t : T} {v : Ket n q H}
    {D : Readout n q H W R} {e : X × Y ↪ W} (eta : Capacity.tol p ≤ 1-ε)
    (rate : min (d*L*Nat.log 2 L) S ≤ C*k) (hl : 1 ≤ L) (ceiling : 2^L ≤ S)
    (hard : t ∉ easy r (cutoff L k A q r) v (projected e D) F (Capacity.tol p)) :
    Hard L d S C A q r ε v D (graph e (F t)) := by
  intro P h
  have a := beyond hl (longer P eta h hard)
  have b := rate.trans (Nat.mul_le_mul_left C a)
  rw [← mul_assoc] at b
  exact ⟨b, fun _ large depth => linear_cost large depth ceiling b⟩

/-- The ensemble and its power exponent precede every choice of competing
machine. The exceptional set may depend on the machine, not on its programs. -/
def Typical (L d S C k : ℕ) (ε : ℝ) (goals : T → W → ℂ) :=
  ∀ (n q r A : ℕ), n ≤ L^A → ∀ (H R : Type) [Fintype H] [Fintype R]
    (v : Ket n q H) (D : Readout n q H W R),
    ∃ bad : Finset T, bad.card * 2^k ≤ 2 * Fintype.card T ∧
      ∀ t ∉ bad, Hard L d S C A q r ε v D (goals t)

theorem typical [Nonempty X] {F : T → X → Y} (e : X × Y ↪ W) (hp : Budget F p k)
    (eta : Capacity.tol p ≤ 1-ε)
    (rate : min (d*L*Nat.log 2 L) S ≤ C*k) (hl : 1 ≤ L) (ceiling : 2^L ≤ S) :
    Typical L d S C k ε (fun t => graph e (F t)) := by
  intro n q r A hn H R _ _ v D
  exact ⟨_, exceptional hp hn v (projected e D) r, fun _ h => outside eta rate hl ceiling h⟩

end FTQC.Instruments
end

