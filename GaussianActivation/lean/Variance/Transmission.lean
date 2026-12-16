module

public import Variance.Operational
public import Variance.Regroup
public import Variance.Finite
public import Variance.Direct

@[expose] public section

noncomputable section
namespace Variance.Transmission
open Channel Matrix Converse Tensor States Real
open scoped ComplexOrder Matrix.Norms.L2Operator
universe u v w
variable {A : Type u} {B : Type v} {I : Type w}
    [Fintype A] [Fintype B] [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq I]
    [Nonempty A] {K : I → Matrix B A ℂ} {b m : ℕ}

/-- Two grouping levels, each with room for rounding and discarded slots. -/
theorem rate_of_state (hK : ∑ i, (K i)ᴴ * K i = 1) (hb : 0 < b) (hm : 0 < m)
    {ρ : Op (Fin m → Fin b → A)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    {R : ℝ} (hR : 0 ≤ R)
    (hg : R < information (family (Fin m) (family (Fin b) K)) ρ hp) :
    ∃ r : ℝ, 0 < r ∧ R < r*b*m*log 2 ∧ achievable (fun n => family (Fin n) K) r := by
  obtain ⟨a,ha,ha'⟩ := exists_between hg
  obtain ⟨c,hc,hc'⟩ := exists_between ha'
  obtain ⟨d,hd,hd'⟩ := exists_between hc'
  have h₁ : 0 < a := hR.trans_lt ha
  have h₂ := h₁.trans hc
  have h₃ := h₂.trans hd
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hb' : 0 < (b:ℝ) := by positivity
  have hm' : 0 < (m:ℝ) := by positivity
  have hk := trace_preserving (κ := Fin b) hK
  have hcoded := Coding.direct _ (trace_preserving (κ := Fin m) hk) ρ hp ht (d / log 2)
    (by positivity) (by rw [div_mul_cancel₀ _ hl.ne']; exact hd')
  have hgroup := Padding.ungroup hk hm (r := c / log 2 / m) (by positivity)
    (by rw [div_mul_cancel₀ _ hm'.ne']; exact (div_lt_div_iff_of_pos_right hl).mpr hd) hcoded
  refine ⟨a / log 2 / m / b,by positivity,?_,Padding.ungroup hK hb (by positivity) ?_ hgroup⟩
  · rwa [div_mul_cancel₀ _ hb'.ne',div_mul_cancel₀ _ hm'.ne',div_mul_cancel₀ _ hl.ne']
  · rw [div_mul_cancel₀ _ hb'.ne',div_lt_div_iff_of_pos_right hm',div_lt_div_iff_of_pos_right hl]
    exact hc

/-- A finite violation suffices by the finite-state theorem and the
direct construction of transmission codes. -/
theorem of_failure (hK : ∑ i, (K i)ᴴ * K i = 1) (hb : 0 < b)
    (h : ¬ Holds (pull (family (Fin b) K))) :
    ∃ r : ℝ, 0 < r ∧ achievable (fun n => family (Fin n) K) r := by
  obtain ⟨m,hm,ρ,hp,ht,hg⟩ := Bridge.positive_information (trace_preserving hK) h
  obtain ⟨r,hr,_,hs⟩ := rate_of_state hK hb hm hp ht le_rfl hg
  exact ⟨r,hr,hs⟩

/-- Positive unassisted rate exactly when there is a strict finite-block
variance violation. Both directions use the same rate convention. -/
theorem criterion (hK : ∑ i, (K i)ᴴ * K i = 1) :
    (∃ r : ℝ, 0 < r ∧ achievable (fun n => family (Fin n) K) r) ↔
    (∃ b : ℕ, 0 < b ∧ ¬ Holds (pull (family (Fin b) K))) := by
  refine ⟨positive_rate_witness _ (fun _ => trace_preserving hK),?_⟩
  rintro ⟨b,hb,h⟩
  exact of_failure hK hb h

open Parameters Scales

/-- Quantitative rate statement per original use, with margin on b uses. -/
theorem rate_of_margin (hK : ∑ i, (K i)ᴴ * K i = 1) (hb : 0 < b)
    {u : (Fin b → A) → ℂ} {T : Op (Fin b → B)} {h : ℝ}
    (hu : star u ⬝ᵥ u = 1) (hc : star u ⬝ᵥ (pull (family (Fin b) K) T *ᵥ u) = 0)
    (hn : ‖T‖ ≤ 1) (hp : 0 < h) (hh : h ≤ 1)
    (ht : (star u ⬝ᵥ (deficit (pull (family (Fin b) K)) T *ᵥ u)).re ≤ -h) :
    ∃ r : ℝ, 1 / (b * (copies (scale h) : ℝ) * size (scale h) * log 2) < r ∧
      achievable (fun n => family (Fin n) K) r := by
  obtain ⟨w,a,c,_,_,_,_,_,_,hρ,hg⟩ :=
    Bridge.finite_state (trace_preserving hK) hu (T := T) hc hn hp hh ht
  have hs : 0 < size (scale h) := lt_of_lt_of_le zero_lt_one (size_ge _)
  have hm : 0 < copies (scale h) := Nat.ceil_pos.mpr (by positivity)
  have hl : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨r,_,hr,hcode⟩ := rate_of_state hK hb hm _ hρ (by positivity) hg
  refine ⟨r,(div_lt_iff₀ (by positivity)).mpr ?_,hcode⟩
  exact ((div_lt_iff₀ hs).mp hr).trans_eq (by ring)

open Operational

omit [Nonempty A] in
/-- The finite input, in a single product basis on all physical uses. -/
theorem one_block (hK : ∑ i, (K i)ᴴ * K i = 1) (hb : 0 < b)
    (h : ¬ Holds (pull (family (Fin b) K))) :
    ∃ n : ℕ, 0 < n ∧ ∃ (ρ : Op (Fin n → A)) (hp : ρ.PosSemidef),
      ρ.trace = 1 ∧ 0 < information (family (Fin n) K) ρ hp := by
  obtain ⟨m,hm,ρ,hp,ht,hg⟩ := Bridge.positive_information (trace_preserving hK) h
  obtain ⟨σ,hq,hs,he⟩ := Regroup.flatten (K := K) hp ht
  exact ⟨m*b,Nat.mul_pos hm hb,σ,hq,hs,he.symm ▸ hg⟩

/-- Equivalence in terms of the supremum of the achievable rates. -/
theorem capacity_iff (hK : ∑ i, (K i)ᴴ * K i = 1) :
    0 < capacity K ↔ ∃ b : ℕ, 0 < b ∧ ¬ Holds (pull (family (Fin b) K)) :=
  (positive_iff hK).trans (criterion hK)

theorem information_iff (hK : ∑ i, (K i)ᴴ * K i = 1) :
    0 < capacity K ↔
    ∃ n : ℕ, 0 < n ∧ ∃ (ρ : Op (Fin n → A)) (hp : ρ.PosSemidef),
      ρ.trace = 1 ∧ 0 < information (family (Fin n) K) ρ hp := by
  constructor
  · intro h
    obtain ⟨b,hb,h⟩ := (capacity_iff hK).mp h
    exact one_block hK hb h
  · rintro ⟨n,hn,ρ,hp,ht,hg⟩
    let a := information (family (Fin n) K) ρ hp
    have h2 : 0 < log 2 := log_pos (by norm_num)
    have ha : 0 < a := hg
    have hs : 0 < a/2/log 2 := by positivity
    have hd := Coding.direct _ (trace_preserving hK) ρ hp ht _ hs
      (by rw [div_mul_cancel₀ _ h2.ne']; exact half_lt_self ha)
    have hn' : 0 < (n:ℝ) := by positivity
    have hx : (a/2/log 2/2/n)*n < a/2/log 2 := by
      rw [div_mul_cancel₀ _ hn'.ne']
      exact half_lt_self hs
    exact (positive_iff hK).mpr ⟨_,by positivity,Padding.ungroup hK hn hs hx hd⟩

end Variance.Transmission
end
