module

public import UnitaryCapacity.SingleSite
public import UnitaryCapacity.Capacity
public import UnitaryCapacity.Compound

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Kronecker MatrixOrder

/-! Operational conclusions from the common one-site data.
The exponential bound is uniform over every code of the stated
block length and rate, including joint coding across different sites. -/
namespace UnitaryCapacity.LocalCapacity
open Operators Channel Context Expect Site Stationary Transport
open Operational Additivity Coding Filter Topology
open scoped ComplexOrder
attribute [local instance] Witness.finF Witness.decF
  Witness.finI Witness.decI Witness.finY Witness.decY Witness.neY

section Single
variable {A E : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype E] {K : E → Matrix A A ℂ} {h : ℝ}

theorem exponential (W : Witness K h) (g : ℝ) (hg : 0 < g) :
    ∃ c : ℝ,0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ,0 < k → (n:ℝ)*(h+g) ≤ Real.log k →
      ∀ u : ℝ,feasible (power K n) k u → u ≤ Real.exp (-((n:ℝ)*c)) := by
  have H := Strong.exponential W.tp W.normalized W.receiver W.weights W.diagonal
    W.stationarity
  have H' : ∃ c : ℝ,0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ,0 < k → (n:ℝ)*(coherent W.L W.θ+g) ≤ Real.log k →
      ∀ u : ℝ,feasible (power W.L n) k u → u ≤ Real.exp (-((n:ℝ)*c)) := by
    refine H ?_ g hg
    intro n _ X hx h₁
    obtain ⟨_,_,_,hw,hw',hcost⟩ :=
      Site.comparison (S := Fin n) (A := fun _ => A) (E := fun _ => E)
        (K := fun _ => K) (h := fun _ => h) (fun _ => W) hx h₁
    exact ⟨_,hw',hw,hcost⟩
  rw [W.at_ref] at H'
  obtain ⟨c,hc,he⟩ := H'
  refine ⟨c,hc,he.mono fun n hb k hk hk' u hx => hb k hk hk' u ?_⟩
  exact (powers_aligned W.left W.right W.aligned n hk u).mp hx

theorem identify [DecidableEq E] (W : Witness K h) :
    capacity K=h ∧ Q₁ K=h ∧ ∀ R : ℝ,achievable K R ↔ 0 ≤ R ∧ R ≤ h := by
  have he := exponential W
  have hv := (SingleSite.optimized W).1
  rw [← hv] at he
  obtain ⟨h₁,h₂⟩ := Capacity.identify W.tpK he
  rw [hv] at h₁ h₂
  exact ⟨h₁,hv,h₂⟩

end Single

section Product
variable {S : Type} [Fintype S] [DecidableEq S] {A E : S → Type}
    [∀ s,Fintype (A s)] [∀ s,DecidableEq (A s)] [∀ s,Nonempty (A s)]
    [∀ s,Fintype (E s)] {K : Family E A} {h : S → ℝ}

theorem compound (W : ∀ s,Witness (K s) (h s)) (g : ℝ) (hg : 0 < g) :
    ∃ c : ℝ,0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ,0 < k → (n:ℝ)*((∑ s,h s)+g) ≤ Real.log k →
      ∀ u : ℝ,feasible (power (prodK K) n) k u → u ≤ Real.exp (-((n:ℝ)*c)) := by
  have he : (∑ s,h s)=∑ s,coherent (W s).L (W s).θ :=
    Finset.sum_congr rfl fun s _ => (W s).at_ref.symm
  rw [he]
  refine Compound.align (F := fun s => (W s).F) (L := fun s => (W s).L)
    (U := fun s => (W s).U) (fun s => (W s).left) (fun s => (W s).right)
    (fun s => (W s).aligned) (Compound.exponential (θ := fun s => (W s).θ)
      (r := fun s => (W s).r) (fun s => (W s).tp) (fun s => (W s).normalized)
      (fun s => (W s).receiver) (fun s => (W s).weights) (fun s => (W s).diagonal)
      (fun s => (W s).stationarity) ?_ g hg)
  intro n _ L' R' Y X hx hx'
  obtain ⟨_,_,_,hw,hw',hcost⟩ :=
    Site.comparison (S := Fin n × S) (A := fun s => A s.2) (E := fun s => E s.2)
      (K := fun s => K s.2) (h := fun s => h s.2) (fun s => W s.2) hx hx'
  exact ⟨_,hw',hw,hcost⟩

theorem product [∀ s,DecidableEq (E s)] (W : ∀ s,Witness (K s) (h s)) :
    capacity (prodK K)=(∑ s,h s) ∧ Q₁ (prodK K)=(∑ s,h s) ∧
    capacity (prodK K)=(∑ s,capacity (K s)) ∧
    (∀ R : ℝ,achievable (prodK K) R ↔ 0 ≤ R ∧ R ≤ ∑ s,h s) ∧
    (∀ ρ : Matrix (Tuple A) (Tuple A) ℂ,ρ.PosSemidef → ρ.trace=1 →
      coherent (prodK K) ρ ≤ ∑ s,h s) ∧
    ∃! ρ : Matrix (Tuple A) (Tuple A) ℂ,ρ.PosSemidef ∧ ρ.trace=1 ∧
      coherent (prodK K) ρ=Q₁ (prodK K) := by
  obtain ⟨hv,hm,hu⟩ := LocalProducts.optimized W
  have he := compound W
  rw [← hv] at he
  obtain ⟨hc,hr⟩ := Capacity.identify (prodK_tp (K := K) (fun s => (W s).tpK)) he
  rw [hv] at hc hr
  exact ⟨hc,hv,hc.trans (Finset.sum_congr rfl fun s _ => (identify (W s)).1.symm),
    hr,hm,hu⟩

end Product

end UnitaryCapacity.LocalCapacity

