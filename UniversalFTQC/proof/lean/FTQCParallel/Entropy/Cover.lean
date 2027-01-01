module
public import FTQCParallel.Entropy.Distance
public import FTQCParallel.Entropy.Targets
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
noncomputable section
namespace FTQCParallel.Entropy
open FTQC FTQC.Outputs Matrix Finset
open scoped Classical BigOperators ComplexOrder
variable {W : Type} [Fintype W] [DecidableEq W]
  {P : Set (W → ℂ)} {ε : ℝ} {p : ℕ}

def Covers (P : Set (W → ℂ)) (ε : ℝ) (C : Finset (Mat W)) : Prop :=
  (∀ ρ ∈ C, IsState ρ) ∧ ∀ x ∈ P, ∃ ρ ∈ C, Within ρ (Outputs.pure x) ε

def sizes (P : Set (W → ℂ)) (ε : ℝ) := {n : ℕ | ∃ C, Covers P ε C ∧ C.card = n}
def number (P : Set (W → ℂ)) (ε : ℝ) := sInf (sizes P ε)
def entropy (P : Set (W → ℂ)) (ε : ℝ) := Real.logb 2 (number P ε)

theorem Covers.upper {C : Finset (Mat W)} (c : Covers P ε C) :
    number P ε ≤ C.card := Nat.sInf_le (show C.card ∈ sizes P ε from ⟨_,c,rfl⟩)

theorem exact_upper {A : Type} (s : Finset A) (x : A → W → ℂ) (he : 0 ≤ ε)
    (u : ∀ i ∈ s, energy (x i) = 1) (all : ∀ v ∈ P, ∃ i ∈ s, x i = v) :
    number P ε ≤ s.card := by
  suffices Covers P ε (s.image fun i => Outputs.pure (x i)) from this.upper.trans card_image_le
  constructor
  · intro ρ h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact pure_state (u i hi)
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := all v hv
    exact ⟨_,mem_image.mpr ⟨i,hi,rfl⟩,within_self _ he⟩

theorem sphere_upper (he : 0 < ε) (u : ∀ x ∈ P, energy x = 1) :
    (sizes P ε).Nonempty ∧ (number P ε : ℝ) ≤ (1+2/ε)^(2*Fintype.card W) := by
  obtain ⟨s,b,unit,net⟩ := complex_net W he
  let C := s.image fun y => Outputs.pure (fun i => y i)
  have one (y) (hy : y ∈ s) : energy (fun i => y i) = 1 := by
    rw [energy,← EuclideanSpace.norm_sq_eq,unit y hy,one_pow]
  have ok : Covers P ε C := by
    constructor
    · intro ρ hρ
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hρ
      exact pure_state (one y hy)
    intro x hx
    let z : EuclideanSpace ℂ W := WithLp.toLp 2 x
    have hz : ‖z‖ = 1 := by
      rw [EuclideanSpace.norm_eq,show (∑ i, ‖z i‖ ^ 2) = 1 from u x hx,Real.sqrt_one]
    obtain ⟨y,hy,le⟩ := net z hz
    refine ⟨_,mem_image.mpr ⟨y,hy,rfl⟩,pure_bound _ _ (one y hy) (u x hx) he.le ?_⟩
    have h := pow_le_pow_left₀ dist_nonneg (show dist y z ≤ ε by rwa [dist_comm]) 2
    rw [dist_eq_norm,EuclideanSpace.norm_sq_eq] at h
    exact h
  exact ⟨⟨_,C,ok,rfl⟩,(Nat.cast_le.mpr (ok.upper.trans card_image_le)).trans b⟩

def InFamily (A : Ensemble W) (P : Set (W → ℂ)) :=
  ∀ t, graph A.e (A.F t) ∈ P

def Achieves (P : Set (W → ℂ)) (p K C : ℕ) :=
  ∃ A : Ensemble W, InFamily A P ∧ Budget A.F p A.k ∧ K ≤ C*A.k

theorem center_bound (A : Ensemble W) (b : Budget A.F p A.k)
    (he : Capacity.tol p ≤ 1-ε) {ρ : Mat W} (hρ : IsState ρ) :
    (univ.filter fun t => Within ρ (Outputs.pure (graph A.e (A.F t))) ε).card *
      2^(2*A.k) ≤ Fintype.card A.T := by
  obtain ⟨v,hv,rfl⟩ := purify hρ.1 hρ.2
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (b.list (project A.e v))
  intro t ht
  obtain ⟨h,le⟩ := (mem_filter.mp ht).2
  have eq := hρ.2.trans (pure_state (graph_unit A.e (A.F t))).2.symm
  have d := close_prob A.e (A.F t) v hv (trace_to_close h eq le)
  exact mem_filter.mpr ⟨mem_univ _,by linarith [show 0 < Capacity.tol p by unfold Capacity.tol; positivity]⟩

theorem cover_lower (A : Ensemble W) (b : Budget A.F p A.k) (inside : InFamily A P)
    (he : Capacity.tol p ≤ 1-ε) (nonempty : (sizes P ε).Nonempty) :
    2^(2*A.k) ≤ number P ε := by
  obtain ⟨C,ok,eq⟩ := (show number P ε ∈ sizes P ε from Nat.sInf_mem nonempty)
  let E := fun ρ => univ.filter fun t => Within ρ (Outputs.pure (graph A.e (A.F t))) ε
  have sub : (univ : Finset A.T) ⊆ C.biUnion E := by
    intro t _
    obtain ⟨ρ,hρ,h⟩ := ok.2 _ (inside t)
    exact mem_biUnion.mpr ⟨ρ,hρ,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have u := (card_le_card sub).trans card_biUnion_le
  rw [card_univ] at u
  apply le_of_mul_le_mul_left _ (Fintype.card_pos (α:=A.T))
  calc
    _ ≤ (∑ ρ ∈ C, (E ρ).card) * 2^(2*A.k) := Nat.mul_le_mul_right _ u
    _ ≤ ∑ _ρ ∈ C, Fintype.card A.T := by
      rw [sum_mul]
      exact sum_le_sum fun ρ hρ => center_bound A b he (ok.1 ρ hρ)
    _ = _ := by rw [sum_const,smul_eq_mul,eq,mul_comm]

end FTQCParallel.Entropy
end
