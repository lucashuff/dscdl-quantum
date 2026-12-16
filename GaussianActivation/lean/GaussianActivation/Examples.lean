module

public import GaussianActivation.Broadcast

@[expose] public section
noncomputable section

namespace GaussianActivation.Boson
open scoped ENNReal

def Superactivates {X Y Z W : System} (N : Wire X Y) (H : Wire Z W) (E : ℝ) :=
  ZeroRates N ∧ ZeroRates H ∧ 0 < Q (N.prod H) E ∧ 0 < P (N.prod H) E

theorem Superactivates.ssy {X Y : System} {N : Wire X Y} {E : ℝ}
    (h : Superactivates N (Hκ 1) E) : Superactivates N smithSmolinYard E := by
  obtain ⟨hq,hp⟩ := same_budget_product N E
  exact ⟨h.1,smithSmolinYard_zero,h.2.2.1.trans_eq hq.symm,h.2.2.2.trans_eq hp.symm⟩

variable {τ y κ E : ℝ}

theorem phase_zero (ht : 0 ≤ τ) (hy : max τ (1-τ) ≤ y) : ZeroRates (process (phase τ y)) :=
  (coupled _ _ _ (Phase.two_outputs ht hy)).zero (valid _ _ _ (Phase.physical ht hy))

/-- Joint characterization for all physical parameters, with no
individual capacity assertion below the two-output threshold. -/
theorem phase_product (hk : 0 < κ) (ht : 0 ≤ τ) (hy : |1-τ| ≤ y) (he : 0 < E) :
    (0 < Q ((process (phase τ y)).prod (Hκ κ)) E ↔ y < 1+τ) ∧
    (0 < P ((process (phase τ y)).prod (Hκ κ)) E ↔ y < 1+τ) := by
  have h := universal_all_kappa _ hk ((Phase.cp_iff ht).mpr hy) he
  rwa [Phase.ppt_iff ht,not_le] at h

theorem superactivation_strip (hk : 0 < κ) (ht : 0 < τ) (hy : max τ (1-τ) ≤ y)
    (hu : y < 1+τ) (he : 0 < E) : Superactivates (process (phase τ y)) (Hκ κ) E := by
  have h := phase_product hk ht.le ((Phase.cp_iff ht.le).mp (Phase.physical ht.le hy)) he
  exact ⟨phase_zero ht.le hy,helper_zero_all hk,h.1.mpr hu,h.2.mpr hu⟩

theorem ssy_strip (ht : 0 < τ) (hy : max τ (1-τ) ≤ y) (hu : y < 1+τ) (he : 0 < E) :
    Superactivates (process (phase τ y)) smithSmolinYard E :=
  (superactivation_strip one_pos ht hy hu he).ssy

theorem above_strip (hk : 0 < κ) (ht : 0 ≤ τ) (hu : 1+τ ≤ y) :
    ZeroRates ((process (phase τ y)).prod (Hκ κ)) :=
  product_zero _ hk (Phase.physical ht (max_le (by linarith) (by linarith)))
    ((Phase.ppt_iff ht).mpr hu)

theorem ssy_above_strip (ht : 0 ≤ τ) (hu : 1+τ ≤ y) :
    ZeroRates ((process (phase τ y)).prod smithSmolinYard) :=
  ((Related.refl _).prod smithSmolinYard_phase.symm).zeros (above_strip one_pos ht hu)

def loss (η : ℝ) := phase η (1-η)

theorem pure_loss (hk : 0 < κ) (ht : 0 < τ) (hu : τ ≤ 1/2) (he : 0 < E) :
    Superactivates (process (loss τ)) (Hκ κ) E :=
  superactivation_strip hk ht (max_le (by linarith) le_rfl) (by linarith) he

theorem ssy_pure_loss (ht : 0 < τ) (hu : τ ≤ 1/2) (he : 0 < E) :
    Superactivates (process (loss τ)) smithSmolinYard E :=
  (pure_loss one_pos ht hu he).ssy

theorem pure_loss_positive (hk : 0 < κ) (ht : 0 < τ) (hu : τ ≤ 1) (he : 0 < E) :
    0 < Q ((process (loss τ)).prod (Hκ κ)) E ∧ 0 < P ((process (loss τ)).prod (Hκ κ)) E := by
  obtain ⟨hq,hp⟩ := phase_product hk ht.le (abs_of_nonneg (sub_nonneg.mpr hu)).le he
  exact ⟨hq.mpr (by linarith),hp.mpr (by linarith)⟩

theorem zero_loss_parameter (hk : 0 < κ) :
    ZeroRates ((process (loss 0)).prod (Hκ κ)) := above_strip hk le_rfl (by norm_num)

theorem additive (hk : 0 < κ) (hy : 1 ≤ y) (hu : y < 2) (he : 0 < E) :
    Superactivates (process (phase 1 y)) (Hκ κ) E :=
  superactivation_strip hk one_pos (max_le hy (by linarith)) (by linarith) he

theorem amplifier (hk : 0 < κ) (ht : 1 < τ) (hy : τ ≤ y) (hu : y < 1+τ) (he : 0 < E) :
    Superactivates (process (phase τ y)) (Hκ κ) E :=
  superactivation_strip hk (one_pos.trans ht) (max_le hy (by linarith)) hu he

theorem one_one (hk : 0 < κ) (he : 0 < E) :
    Superactivates (process (phase 1 1)) (Hκ κ) E :=
  additive hk le_rfl (by norm_num) he

theorem two_two (hk : 0 < κ) (he : 0 < E) :
    Superactivates (process (phase 2 2)) (Hκ κ) E :=
  amplifier hk (by norm_num) le_rfl (by norm_num) he

theorem ssy_additive (hy : 1 ≤ y) (hu : y < 2) (he : 0 < E) :
    Superactivates (process (phase 1 y)) smithSmolinYard E := (additive one_pos hy hu he).ssy

theorem ssy_amplifier (ht : 1 < τ) (hy : τ ≤ y) (hu : y < 1+τ) (he : 0 < E) :
    Superactivates (process (phase τ y)) smithSmolinYard E :=
  (amplifier one_pos ht hy hu he).ssy

theorem ssy_examples (he : 0 < E) :
    Superactivates (process (phase 1 1)) smithSmolinYard E ∧
    Superactivates (process (phase 2 2)) smithSmolinYard E :=
  ⟨(one_one one_pos he).ssy,(two_two one_pos he).ssy⟩

theorem additive_sigma {σ : ℝ} (hk : 0 < κ) (hl : 1/Real.sqrt 2 ≤ σ)
    (hu : σ < 1) (he : 0 < E) :
    Superactivates (process (additiveNoise σ)) (Hκ κ) E := by
  obtain ⟨h1,h2⟩ := (noise_interval (le_trans (by positivity) hl)).mpr ⟨hl,hu⟩
  exact additive hk h1 h2 he

theorem sigma_lower (hk : 0 < κ) (he : 0 < E) :
    Superactivates (process (additiveNoise (1/Real.sqrt 2))) (Hκ κ) E := by
  rw [additiveNoise,noise_lower_value]
  exact one_one hk he

theorem sigma_upper {σ : ℝ} (hk : 0 < κ) (h : 1 ≤ σ) :
    ZeroRates ((process (additiveNoise σ)).prod (Hκ κ)) :=
  above_strip hk zero_le_one (by nlinarith)

theorem ssy_sigma {σ : ℝ} (hl : 1/Real.sqrt 2 ≤ σ) (hu : σ < 1) (he : 0 < E) :
    Superactivates (process (additiveNoise σ)) smithSmolinYard E :=
  (additive_sigma one_pos hl hu he).ssy

theorem ssy_upper {σ : ℝ} (h : 1 ≤ σ) :
    ZeroRates ((process (additiveNoise σ)).prod smithSmolinYard) :=
  ssy_above_strip zero_le_one (by nlinarith)

end GaussianActivation.Boson
end
