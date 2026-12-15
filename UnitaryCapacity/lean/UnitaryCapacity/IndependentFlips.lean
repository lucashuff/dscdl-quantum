module

public import UnitaryCapacity.Binary
public import UnitaryCapacity.PauliOperational
public import UnitaryCapacity.Biased
public import UnitaryCapacity.Amplitude

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Independent X and Z errors. The third nonidentity weight is the
joint event and is smaller than each single-error weight for rates at
most one half. The exact capacity then splits into two binary terms. -/
namespace UnitaryCapacity.IndependentFlips
open Stationary Transport Additivity Operational PauliData Pauli PauliChannel PauliReference

theorem expand (p q : ℝ) :
    p*q*Real.log (p*q)=p*q*(Real.log p+Real.log q) := by
  by_cases hp : p=0
  · simp [hp]
  by_cases hq : q=0
  · simp [hq]
  rw [Real.log_mul hp hq]

theorem entropy (u v : ℝ) :
    hashing (Biased.weights (1/2-v) u) = Real.log 2 - Amplitude.H u - Amplitude.H v := by
  rw [hashing]
  simp only [Label,Fin.sum_univ_succ,Biased.weights,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Matrix.cons_val_fin_one,Finset.sum_empty,Finset.univ_eq_empty,add_zero]
  rw [show (1:ℝ)/2+(1/2-v)=1-v by ring,show (1:ℝ)/2-(1/2-v)=v by ring]
  unfold Amplitude.H
  simp_rw [expand]
  ring

theorem valid {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u ≤ 1/2) (hv' : v ≤ 1/2) :
    let p := Biased.weights (1/2-v) u
    (∀ i,0 ≤ p i) ∧ (∑ i,p i=1) ∧
    ((∀ i,i ≠ 0 → p i ≤ 1/600) ↔ u*(1-v) ≤ 1/600 ∧ v*(1-u) ≤ 1/600) := by
  intro p
  have hp : p = ![(1-v)*(1-u),(1-v)*u,v*u,v*(1-u)] := by
    simp only [p,Biased.weights,show (1:ℝ)/2+(1/2-v)=1-v by ring,show (1:ℝ)/2-(1/2-v)=v by ring]
  rw [hp]
  have hu₀ : 0 ≤ 1-u := by linarith
  have hv₀ : 0 ≤ 1-v := by linarith
  refine ⟨fun i => ?_,?_,⟨fun h => ?_,fun ⟨h₁,h₂⟩ i hi => ?_⟩⟩
  · fin_cases i <;> norm_num <;> positivity
  · norm_num [Label,Fin.sum_univ_succ]
    ring
  · exact ⟨by rw [mul_comm]; exact h 1 (by decide),h 3 (by decide)⟩
  have h : v*u ≤ 1/600 := (mul_le_mul_of_nonneg_left (by linarith : u ≤ 1-u) hv).trans h₂
  rw [mul_comm u] at h₁
  fin_cases i <;> first | exact h₁ | exact h | exact h₂ | exact (hi rfl).elim

theorem formula {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u ≤ 1/2) (hv' : v ≤ 1/2)
    (h₁ : u*(1-v) ≤ 1/600) (h₂ : v*(1-u) ≤ 1/600) :
    let L := K (Biased.weights (1/2-v) u)
    capacity L=Q₁ L ∧ capacity L=Real.log 2-Amplitude.H u-Amplitude.H v ∧
      ∀ n : ℕ,Q₁ (power L n)=n*capacity L := by
  intro L
  obtain ⟨hp,hm,h⟩ := valid hu hv hu' hv'
  obtain ⟨hc,hq,_,_,hn⟩ := PauliOperational.exact_capacity hp hm (h.mpr ⟨h₁,h₂⟩)
  exact ⟨hq.symm,hc.trans (entropy u v),fun n => (hn n).1.trans (congrArg ((n:ℝ) * ·) hc.symm)⟩

theorem symmetric {q : ℝ} (hq : 0 ≤ q) (h : q ≤ 1/2) :
    let p := Biased.weights (1/2-q) q
    ((∀ i,i ≠ 0 → p i ≤ 1/600) ↔ q ≤ (1-Real.sqrt (149/150))/2) ∧
    (q ≤ (1-Real.sqrt (149/150))/2 →
      capacity (K p)/Real.log 2 = 1-2*(Amplitude.H q/Real.log 2)) := by
  intro p
  have hh : q*(1-q) ≤ 1/600 ↔ q ≤ (1-Real.sqrt (149/150))/2 := by
    rw [show q ≤ (1-Real.sqrt (149/150))/2 ↔ Real.sqrt (149/150) ≤ 1-2*q by
      constructor <;> intro h' <;> linarith,Real.sqrt_le_iff]
    constructor
    · intro h'
      exact ⟨by linarith,by nlinarith⟩
    rintro ⟨_,h'⟩
    nlinarith
  refine ⟨(valid hq hq h h).2.2.trans (and_self_iff.trans hh),fun h' => ?_⟩
  have hu := hh.mpr h'
  rw [(formula hq hq h h hu hu).2.1]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp
  ring

end UnitaryCapacity.IndependentFlips
