module

public import UnitaryCapacity.Generation

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Capacity defined directly with arbitrary signal-reference states
and a channel decoder. An exact comparison at fixed positive message
dimension gives equivalence of the two operational rate sets. -/
namespace UnitaryCapacity.GenerationCapacity
open Operators Channel Spectral Estimates Exchange Coding Additivity Operational
open Filter Topology
open scoped ComplexOrder

variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E]

def generates (K : E → Matrix A A ℂ) (k : ℕ) (u : ℝ) : Prop :=
  ∃ (g : ℕ) (D : Fin g → Matrix (Fin k) A ℂ)
      (X : Matrix (A × Fin k) (A × Fin k) ℂ),
      (∑ j,(D j)ᴴ*D j=1) ∧ X.PosSemidef ∧ X.trace=1 ∧
      u ≤ (bell (Fin k)*recv (amp D (Fin k)) (recv (amp K (Fin k)) X)).trace.re

def achievableRate (K : E → Matrix A A ℂ) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε : ℝ,0 < ε → ∀ᶠ n : ℕ in atTop,∃ k : ℕ,0 < k ∧
    (n:ℝ)*(R-ε) ≤ Real.log k ∧ generates (power K n) k (1-ε)

def generationCapacity (K : E → Matrix A A ℂ) :=
  sSup {R : ℝ | achievableRate K R}

theorem from_encoder {K : E → Matrix A A ℂ} {k : ℕ} (hk : 0 < k)
    {u : ℝ} (h : feasible K k u) : generates K k u := by
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨f,g,C,D,hC,hD,hf⟩ := h
  have hb := bell_state (M := Fin k)
  refine ⟨g,D,recv (amp C (Fin k)) (bell (Fin k)),hD,recv_pos _ hb.1,
    (recv_trace (amp_tp hC _) _).trans hb.2.1,?_⟩
  have he : amp (composite K C D) (Fin k) =
      composite (amp K (Fin k)) (amp C (Fin k)) (amp D (Fin k)) := by
    funext i
    simp only [amp,composite,← Matrix.mul_kronecker_mul,Matrix.mul_one]
  rw [← fidelity_overlap,he,composite_recv] at hf
  exact hf

theorem to_encoder [Nonempty A] {K : E → Matrix A A ℂ}
    (ht : ∑ e,(K e)ᴴ*K e=1) {k : ℕ} (hk : 0 < k) {u q : ℝ} (hq : 0 ≤ q)
    (hu : q < u) (h : generates K k u) : feasible K k (q^2) := by
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨g,D,X,hD,hx,htr,hu'⟩ := h
  by_contra hn
  refine (not_le.mpr (hu.trans_le hu')) (Generation.mixed ht hD hq ?_ hx htr)
  intro C hC
  exact le_of_not_gt (fun hh => hn (Operational.reindex hC hD hh.le))

theorem rates [Nonempty A] {K : E → Matrix A A ℂ}
    (ht : ∑ e,(K e)ᴴ*K e=1) (R : ℝ) : achievableRate K R ↔ achievable K R := by
  constructor
  · rintro ⟨hR,h⟩
    refine ⟨hR,fun ε hε => ?_⟩
    let η := min (ε/4) (1/4)
    have hη : 0 < η := lt_min (by positivity) (by norm_num)
    have h₁ : η ≤ ε/4 := min_le_left _ _
    have h₂ : η ≤ 1/4 := min_le_right _ _
    refine (h η hη).mono ?_
    rintro n ⟨k,hk,hr,hg⟩
    refine ⟨k,hk,le_trans (mul_le_mul_of_nonneg_left (by linarith)
      (Nat.cast_nonneg n)) hr,?_⟩
    have ht' : ∑ e,(power K n e)ᴴ*power K n e=1 :=
      prodK_tp (S := Fin n) (A := fun _ => A) (B := fun _ => A) (E := fun _ => E)
        (K := fun _ => K) (fun _ => ht)
    obtain ⟨a,b,C,D,hC,hD,hb⟩ := to_encoder ht' hk (q := 1-2*η)
      (by linarith) (by linarith) hg
    exact ⟨a,b,C,D,hC,hD,(show 1-ε ≤ (1-2*η)^2 by nlinarith [sq_nonneg η]).trans hb⟩
  rintro ⟨hR,h⟩
  refine ⟨hR,fun ε hε => (h ε hε).mono ?_⟩
  rintro n ⟨k,hk,hr,hf⟩
  exact ⟨k,hk,hr,from_encoder hk hf⟩

theorem equal [Nonempty A] {K : E → Matrix A A ℂ}
    (ht : ∑ e,(K e)ᴴ*K e=1) : generationCapacity K=capacity K := by
  unfold generationCapacity capacity
  exact congrArg sSup (Set.ext fun R => rates ht R)

end UnitaryCapacity.GenerationCapacity

