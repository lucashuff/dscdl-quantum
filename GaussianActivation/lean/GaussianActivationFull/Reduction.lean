module

public import GaussianActivationFull.Plane

@[expose] public section
noncomputable section

namespace GaussianActivation.Williamson
open Short Module
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {W J : Cross V}

structure Reduction (W J : Cross V) (n : ℕ) where
  coord : V ≃ₗ[ℝ] (Fin n → ℂ)
  ν : Fin n → ℝ
  pos : ∀ i, 0 < ν i
  skew : ∀ z w, J z w = ∑ i, (⟪coord z i,coord w i⟫_ℂ).im
  real : ∀ z w, W z w = ∑ i, ν i * (⟪coord z i,coord w i⟫_ℂ).re

variable {n : ℕ}

def prepend : (ℂ × (Fin n → ℂ)) ≃ₗ[ℝ] (Fin (n+1) → ℂ) where
  toEquiv := Fin.consEquiv (fun _ => ℂ)
  map_add' := by
    intro x y
    funext i
    cases i using Fin.cases <;> simp
  map_smul' := by
    intro r x
    funext i
    cases i using Fin.cases <;> simp

lemma prepend_zero (z : ℂ × (Fin n → ℂ)) : prepend z 0 = z.1 := rfl

lemma prepend_succ (z : ℂ × (Fin n → ℂ)) (i : Fin n) : prepend z i.succ = z.2 i :=
  Fin.cons_succ (α := fun _ => ℂ) z.1 z.2 i

def reduce_step (hw : Definite W) (h : Canonical J) {ν : ℝ} {x y : V} (p : Pair W J ν x y)
    (D : Reduction (restrict W (planeKer J x y)) (restrict J (planeKer J x y)) n) :
    Reduction W J (n+1) where
  coord := ((p.splitOff h).trans ((LinearEquiv.refl ℝ ℂ).prodCongr D.coord)).trans prepend
  ν := Fin.cons ν D.ν
  pos := by
    intro i
    cases i using Fin.cases
    · exact p.freq
    · simp only [Fin.cons_succ,D.pos]
  skew z w := by
    rw [Fin.sum_univ_succ]
    simp only [LinearEquiv.trans_apply,prepend_zero,prepend_succ,LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply,← D.skew]
    exact (p.split_gram h hw _ _).1
  real z w := by
    rw [Fin.sum_univ_succ]
    simp only [LinearEquiv.trans_apply,prepend_zero,prepend_succ,LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply,Fin.cons_zero,Fin.cons_succ,← D.real]
    exact (p.split_gram h hw _ _).2

end GaussianActivation.Williamson

namespace GaussianActivation.Williamson
open Short Module
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {W J : Cross V}

variable [FiniteDimensional ℝ V]

lemma reduction_aux (n : ℕ) (hw : Definite W) (h : Canonical J)
    (hn : finrank ℝ V ≤ n) :
    ∃ (k : ℕ) (D : Reduction W J k), (∀ i, 0 < D.ν i) ∧ (Covers W J → ∀ i, 1 ≤ D.ν i) := by
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    rcases subsingleton_or_nontrivial V with hs|hs
    · let D : Reduction W J 0 :=
        ⟨LinearEquiv.ofSubsingleton _ _,Fin.elim0,fun i => Fin.elim0 i,
          fun z w => by simp [show z = 0 from Subsingleton.elim _ _],
          fun z w => by simp [show z = 0 from Subsingleton.elim _ _]⟩
      exact ⟨_,D,D.pos,fun _ i => Fin.elim0 i⟩
    obtain ⟨ν,x,y,p⟩ := pair_exists hw h
    have hd := p.dimension h
    let K := planeKer J x y
    have hk : finrank ℝ K < n := by unfold K; omega
    obtain ⟨k,D,_,hD⟩ := ih _ hk (hw.restrict K) (p.canonical_restrict h) le_rfl
    refine ⟨k+1,reduce_step hw h p D,(reduce_step hw h p D).pos,?_⟩
    intro hc i
    have hr : Covers (restrict W K) (restrict J K) :=
      ⟨fun u v => hc.1 u v,fun u v => hc.2 u v⟩
    change 1 ≤ Fin.cons (α := fun _ => ℝ) ν D.ν i
    cases i using Fin.cases
    · exact p.ge hc
    · rw [Fin.cons_succ]; exact hD hr _

theorem williamson (hj : Canonical J) (h : Covers W J) :
    ∃ (k : ℕ) (D : Reduction W J k), ∀ i, 1 ≤ D.ν i := by
  obtain ⟨k,D,_,hd⟩ := reduction_aux _ (definite_of_covers hj h) hj le_rfl
  exact ⟨k,D,hd h⟩

theorem darboux (hw : Definite W) (hj : Canonical J) :
    ∃ (k : ℕ) (F : V ≃ₗ[ℝ] (Fin k → ℂ)), ∀ z w,
      J z w = ∑ i, (⟪F z i,F w i⟫_ℂ).im := by
  obtain ⟨k,D,_⟩ := reduction_aux _ hw hj le_rfl
  exact ⟨k,D.coord,D.skew⟩

end GaussianActivation.Williamson

end
