module

public import GaussianActivation.FlagExtension

@[expose] public section
noncomputable section
namespace GaussianActivation

theorem Fixed.all_extend : ∀ D c, Fixed.alphabet D c → D.Extend true := by
  intro D c h
  cases h with
  | ordinary h => exact Fixed.H.transpose_extension Fixed.cp Fixed.ppt _ _ h
  | compressed S => exact S.extend

theorem Fixed.private_zero : ¬Private.Free Fixed.alphabet := Private.zero Fixed.all_extend

namespace Gaussian
variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (N : Gaussian A B)

theorem private_obstruction (h : N.CP) (ht : N.PPT) : ¬Private.Free N.withHelper :=
  Private.zero (Private.parallel_extension (N.transpose_extension h ht) Fixed.all_extend)

theorem private_universal (h : N.CP) {E : ℝ} (he : 0 < E) :
    Private.Positive N.withHelper E ↔ ¬N.PPT :=
  ⟨fun hp ht => N.private_obstruction h ht hp.free,fun ht => N.private_activate h ht he⟩

theorem private_free_iff (h : N.CP) : Private.Free N.withHelper ↔ ¬N.PPT :=
  ⟨fun hp ht => N.private_obstruction h ht hp,fun ht => (N.private_activate h ht one_pos).free⟩

end Gaussian

open scoped ENNReal

def P (S : Alphabet) (E : ℝ) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ // 0 < r ∧ Private.Achieves S E r}, ENNReal.ofReal (r : ℝ)

def Pfin (S : Alphabet) : ℝ≥0∞ := ⨆ E : {E : ℝ // 0 < E}, P S (E : ℝ)

theorem P_pos {S : Alphabet} {E : ℝ} : 0 < P S E ↔ Private.Positive S E := by
  rw [P,lt_iSup_iff]
  constructor
  · rintro ⟨⟨r,h⟩,_⟩
    exact ⟨r,h⟩
  · rintro ⟨r,h,h'⟩
    exact ⟨⟨r,h,h'⟩,ENNReal.ofReal_pos.mpr h⟩

theorem Pfin_pos {S : Alphabet} : 0 < Pfin S ↔ ∃ E : ℝ, 0 < E ∧ Private.Positive S E := by
  rw [Pfin,lt_iSup_iff]
  constructor
  · rintro ⟨⟨E,h⟩,hr⟩
    exact ⟨E,h,P_pos.mp hr⟩
  · rintro ⟨E,h,hr⟩
    exact ⟨⟨E,h⟩,P_pos.mpr hr⟩

theorem Pfin_zero {S : Alphabet} (h : ¬Private.Free S) : Pfin S = 0 := by
  by_contra hn
  obtain ⟨_,_,he⟩ := Pfin_pos.mp (pos_iff_ne_zero.mpr hn)
  exact h he.free

theorem Fixed.Pfin_zero : Pfin Fixed.alphabet = 0 := GaussianActivation.Pfin_zero Fixed.private_zero

theorem Gaussian.Pfin_zero {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (N : Gaussian A B) (h : N.CP) (ht : N.PPT) : Pfin N.alphabet = 0 :=
  GaussianActivation.Pfin_zero (N.private_zero h ht)

theorem universal_private_helper {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (N : Gaussian A B) (h : N.CP) :
    (∀ E : ℝ, 0 < E → (0 < P N.withHelper E ↔ ¬N.PPT)) ∧
    (0 < Pfin N.withHelper ↔ ¬N.PPT) := by
  refine ⟨fun E he => P_pos.trans (N.private_universal h he),?_⟩
  rw [Pfin_pos]
  exact ⟨fun ⟨_,he,hp⟩ => (N.private_universal h he).mp hp,
    fun hn => ⟨1,one_pos,N.private_activate h hn one_pos⟩⟩

end GaussianActivation

namespace GaussianActivation

theorem Phase.private_product_iff {τ y E : ℝ} (ht : 1 ≤ τ) (hy : τ ≤ y) (he : 0 < E) :
    Private.Positive (phase τ y).withHelper E ↔ y < 1+τ := by
  rw [Gaussian.private_universal _ (Phase.valid ht hy) he,Phase.ppt_iff (zero_le_one.trans ht),not_le]

theorem Phase.private_past_upper {τ y : ℝ} (ht : 1 ≤ τ) (hu : 1+τ ≤ y) :
    ¬Private.Free (phase τ y).withHelper :=
  (phase τ y).private_obstruction (Phase.valid ht (by linarith)) ((Phase.ppt_iff (zero_le_one.trans ht)).mpr hu)

def Private.Superactivation (S T : Alphabet) (E : ℝ) : Prop :=
  ¬Private.Free S ∧ ¬Private.Free T ∧ Private.Positive (parallel S T) E

theorem private_strip {τ y E : ℝ} (ht : 1 ≤ τ) (hy : τ ≤ y) (hu : y < 1+τ) (he : 0 < E) :
    Private.Superactivation (phase τ y).alphabet Fixed.alphabet E :=
  ⟨Phase.private_zero ht hy,Fixed.private_zero,(Phase.private_product_iff ht hy he).mpr hu⟩

theorem private_amplifier {τ y E : ℝ} (ht : 1 < τ) (hy : τ ≤ y) (hu : y < 1+τ) (he : 0 < E) :
    Private.Superactivation (phase τ y).alphabet Fixed.alphabet E := private_strip ht.le hy hu he

theorem private_additive {y E : ℝ} (hy : 1 ≤ y) (hu : y < 2) (he : 0 < E) :
    Private.Superactivation (phase 1 y).alphabet Fixed.alphabet E :=
  private_strip le_rfl hy (by linarith) he

theorem private_one_one {E : ℝ} (he : 0 < E) :
    Private.Superactivation (phase 1 1).alphabet Fixed.alphabet E :=
  private_additive le_rfl (by norm_num) he

theorem private_two_two {E : ℝ} (he : 0 < E) :
    Private.Superactivation (phase 2 2).alphabet Fixed.alphabet E :=
  private_amplifier (by norm_num) le_rfl (by norm_num) he

theorem private_additive_sigma {σ E : ℝ} (hl : 1/Real.sqrt 2 ≤ σ) (hu : σ < 1) (he : 0 < E) :
    Private.Superactivation (additiveNoise σ).alphabet Fixed.alphabet E := by
  obtain ⟨hy,ht⟩ := (noise_interval (le_trans (by positivity) hl)).mpr ⟨hl,hu⟩
  exact private_additive hy ht he

theorem private_sigma_lower {E : ℝ} (he : 0 < E) :
    Private.Superactivation (additiveNoise (1/Real.sqrt 2)).alphabet Fixed.alphabet E := by
  rw [additiveNoise,noise_lower_value]
  exact private_one_one he

theorem private_sigma_upper {σ : ℝ} (hs : 1 ≤ σ) :
    ¬Private.Free (additiveNoise σ).withHelper :=
  Phase.private_past_upper le_rfl (by nlinarith)

end GaussianActivation
end
