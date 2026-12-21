module

public import GaussianActivationFull.LossExamples

@[expose] public section
noncomputable section

namespace GaussianActivation.Sensitivity
open Fixed Filter
open scoped InnerProductSpace Topology

variable {κ t : ℝ}

/-- Vary the momentum part of the test gain, with the actual noise and displacement fixed. -/
def perturbGain (κ : ℝ) : Modes →ₗ[ℝ] Modes :=
  axes (0,0) ((Strength.gainScale κ)⁻¹,0)

def nearby (κ t : ℝ) : Gaussian Modes Modes :=
  { Strength.H κ with M := (Strength.H κ).M + t • perturbGain κ }

lemma nearby_zero (κ : ℝ) : nearby κ 0 = Strength.H κ := by
  simp [nearby]

lemma nearby_skew (hk : 0 < κ) (t : ℝ) (x y : Modes) :
    (⟪(nearby κ t).M x,(nearby κ t).M y⟫_ℂ).im =
      (⟪(Strength.H κ).M x,(Strength.H κ).M y⟫_ℂ).im + t * (⟪x,y⟫_ℂ).im := by
  have h := (Strength.gainScale_pos hk).ne'
  simp [mode_im,nearby,Strength.H,Strength.gain,perturbGain,dotR,act_fst,act_snd]
  field_simp
  ring

/-- Interpolating the two positive forms proves complete positivity along this path. -/
theorem nearby_cp (hk : 0 < κ) (ht : 0 ≤ t) (hu : t ≤ 2) : (nearby κ t).CP := by
  rw [Gaussian.cp_iff]
  intro x y
  rw [nearby_skew hk]
  change _ ≤ ((Strength.H κ).Y x x).re + ((Strength.H κ).Y y y).re
  have a := (Gaussian.cp_iff _).mp (Strength.cp hk) x y
  have b := (Gaussian.ppt_iff _).mp (Strength.ppt hk) x y
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hu),mul_le_mul_of_nonneg_left b ht]

def firstTest (κ : ℝ) := join (Strength.mass κ,0) (0,0)
def secondTest (κ : ℝ) := join (0,0) (-κ,1)

lemma skew_test_pair (κ : ℝ) :
    (⟪firstTest κ,secondTest κ⟫_ℂ).im = -Strength.mass κ * κ := by
  simp [firstTest,secondTest,mode_im,dotR]

lemma tight_ppt (hk : 0 < κ) :
    let x := firstTest κ
    let y := secondTest κ
    2*(-(⟪x,y⟫_ℂ).im - (⟪(Strength.H κ).M x,(Strength.H κ).M y⟫_ℂ).im) =
      ((Strength.H κ).Y x x).re + ((Strength.H κ).Y y y).re := by
  intro x y
  rw [Strength.noise hk,Strength.noise hk]
  simp only [Complex.ofReal_re,mode_im,mode_re,x,y,firstTest,secondTest,Strength.H,
    Strength.gain,q_axes,p_axes,q_join,p_join,dotR,act_fst,act_snd]
  ring_nf
  simp only [Strength.gainScale_sq hk]
  field_simp
  linear_combination -(Strength.mass κ) * Strength.mass_sq κ

theorem nearby_not_ppt (hk : 0 < κ) (ht : 0 < t) : ¬(nearby κ t).PPT := by
  intro h
  have hp := (Gaussian.ppt_iff _).mp h (firstTest κ) (secondTest κ)
  rw [nearby_skew hk] at hp
  change _ ≤ ((Strength.H κ).Y (firstTest κ) (firstTest κ)).re +
    ((Strength.H κ).Y (secondTest κ) (secondTest κ)).re at hp
  have he := tight_ppt hk
  dsimp only at he
  rw [skew_test_pair] at hp he
  linarith only [hp,he,mul_pos ht (mul_pos (Strength.mass_pos κ) hk)]

/-- Relative to physical Gaussian channels, even in the slice with the noise and
displacement held fixed, the helper lies on the PPT boundary. -/
theorem helper_ppt_boundary (hk : 0 < κ) :
    (Strength.H κ).CP ∧ (Strength.H κ).PPT ∧
    (Strength.H κ).M.toContinuousLinearMap ∈ closure
      {B : Modes →L[ℝ] Modes | ∃ N : Gaussian Modes Modes,
       N.M.toContinuousLinearMap = B ∧ N.Y = (Strength.H κ).Y ∧ N.d = (Strength.H κ).d ∧
       N.CP ∧ ¬ N.PPT} := by
  refine ⟨Strength.cp hk,Strength.ppt hk,?_⟩
  let f (t : ℝ) := (Strength.H κ).M.toContinuousLinearMap + t • (perturbGain κ).toContinuousLinearMap
  have hf : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (Strength.H κ).M.toContinuousLinearMap) := by
    have a : Continuous f := by unfold f; fun_prop
    have h0 : f 0 = (Strength.H κ).M.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro x
      change (Strength.H κ).M x + (0:ℝ) • perturbGain κ x = _
      rw [zero_smul,add_zero]
      rfl
    rw [← h0]
    exact a.continuousWithinAt
  refine mem_closure_of_tendsto hf ?_
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds (show (0:ℝ) < 2 by norm_num))] with r hr hu
  exact ⟨nearby κ r,rfl,rfl,rfl,nearby_cp hk (le_of_lt hr) (le_of_lt hu),nearby_not_ppt hk hr⟩

end GaussianActivation.Sensitivity

end
