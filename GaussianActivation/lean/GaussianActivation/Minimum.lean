module

public import GaussianActivation.OneMode

@[expose] public section
noncomputable section

namespace GaussianActivation.Gaussian
open Short
variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] (N : Gaussian A B)

/-- Share the measurement noise, retaining two independent copies of
the preparation noise. This realizes a Gaussian broadcast extension. -/
theorem eb_coupling (h : N.EB) : ∃ Z, Coupled N.M N.C Z false := by
  obtain ⟨R,S,he,hr,hs⟩ := h
  let Z := N.V.reLin + S
  refine ⟨Z,?_⟩
  change (N.jointNoise Z false).Positive
  have hd (x u : B) : (N.jointNoise Z false (x,u) (x,u)).re =
      R x x + R u u + S (x+u) (x+u) := by
    rw [joint_diag]
    change N.Y.reLin x x + N.Y.reLin u u + 2*(N.V.reLin x u + S x u - N.V.reLin x u) = _
    simp only [he,LinearMap.add_apply,map_add,hs.1 u x]
    ring
  rintro ⟨x,u⟩ ⟨y,v⟩
  simp only [joint_im, Bool.false_eq_true,ite_false,hd]
  have h1 : 2*(N.C x y).im ≤ R x x + R y y := hr.2 x y
  have h2 : 2*(N.C u v).im ≤ R u u + R v v := hr.2 u v
  have h3 : 2*(N.V (y+v) (x+u)).im ≤ S (y+v) (y+v) + S (x+u) (x+u) :=
    hs.2 (y+v) (x+u)
  rw [N.V.im_swap (x+u) (y+v)] at h3
  linarith only [h1,h2,h3]

end GaussianActivation.Gaussian

namespace GaussianActivation.Boson
open Module
open scoped ENNReal

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] (N : Gaussian A B)
    {κ E : ℝ}

theorem one_mode_criterion (hk : 0 < κ) (hc : N.CP) (he : 0 < E)
    (hm : finrank ℂ A ≤ 1 ∨ finrank ℂ B ≤ 1) :
    (0 < Q ((process N).prod (Hκ κ)) E ↔ ¬N.EB) ∧
    (0 < P ((process N).prod (Hκ κ)) E ↔ ¬N.EB) := by
  rw [N.one_mode hc hm]
  exact universal_all_kappa N hk hc he

theorem ssy_one_mode_criterion (hc : N.CP) (he : 0 < E)
    (hm : finrank ℂ A ≤ 1 ∨ finrank ℂ B ≤ 1) :
    (0 < Q ((process N).prod smithSmolinYard) E ↔ ¬N.EB) ∧
    (0 < P ((process N).prod smithSmolinYard) E ↔ ¬N.EB) := by
  rw [N.one_mode hc hm]
  exact universal_smith_smolin_yard N hc he

theorem eb_with_noise (hc : N.CP) (h : N.EB) :
    ZeroRates ((process (phase 1 1)).prod (process N)) := by
  let : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  obtain ⟨Z,hz⟩ := N.eb_coupling h
  have hy : max (1:ℝ) (1-1) ≤ 1 := by norm_num
  exact ((coupled _ _ _ (Phase.two_outputs zero_le_one hy)).prod (coupled N _ _ hz)).zero
    ((valid _ _ _ (Phase.physical zero_le_one hy)).prod (valid N _ _ hc))

/-- Even the single non-PPT additive-noise partner at one budget
requires a PPT helper with at least two modes on each side. -/
theorem minimum_size (hc : N.CP) (ht : N.PPT)
    (h : 0 < Q ((process (phase 1 1)).prod (process N)) E ∨
      0 < P ((process (phase 1 1)).prod (process N)) E) :
    2 ≤ finrank ℂ A ∧ 2 ≤ finrank ℂ B := by
  by_contra hm
  have hz := eb_with_noise N hc ((N.one_mode hc (by omega)).mpr ht)
  exact h.elim (fun hq => hq.ne (hz.1.2 E).symm) (fun hp => hp.ne (hz.2.2 E).symm)

end GaussianActivation.Boson
end
