module

public import GaussianActivation.LastComparison

@[expose] public section
noncomputable section

namespace GaussianActivation.Boson
open scoped ENNReal
variable {κ E : ℝ}

/-- The helper is determined by κ alone, in canonical input and output axes. -/
abbrev Hκ (κ : ℝ) := Strength.wire κ

theorem helper_transpose (hk : 0 < κ) : Twin (Hκ κ) true :=
  transpose_twin _ _ _ (Strength.cp hk) (Strength.ppt hk)

theorem helper_zero_all (hk : 0 < κ) : ZeroRates (Hκ κ) :=
  (helper_transpose hk).zero (Strength.wire_valid hk)

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] (N : Gaussian A B)

theorem ppt_zero_rates (h : N.CP) (ht : N.PPT) : ZeroRates (process N) := by
  let : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  exact gaussian_zero N _ _ h ht

theorem ppt_private_zero (h : N.CP) (ht : N.PPT) :
    Obstructed (process N) (@PrivateCode) ∧ ∀ E, P (process N) E = 0 :=
  (ppt_zero_rates N h ht).2

theorem product_zero (hk : 0 < κ) (h : N.CP) (ht : N.PPT) :
    ZeroRates ((process N).prod (Hκ κ)) := by
  let : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  exact ((transpose_twin N _ _ h ht).prod (helper_transpose hk)).zero
    ((valid _ _ _ h).prod (Strength.wire_valid hk))

theorem physical_alphabet (hk : 0 < κ) (h : N.CP) :
    Implements ((process N).prod (Hκ κ)) (parallel N.alphabet (Strength.alphabet κ)) := by
  let : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  exact (ordinary N _ _).parallel (Strength.implements κ) (valid _ _ _ h)
    (Strength.wire_valid hk) (vacuum _) (vacuum axes)

/-- Universal activation at every positive budget. Q and P quantify
arbitrary joint block encoders and receiver decoders, and secrecy is
tested on the actual product wire before the receiver operations. -/
theorem universal_all_kappa (hk : 0 < κ) (h : N.CP) (he : 0 < E) :
    (0 < Q ((process N).prod (Hκ κ)) E ↔ ¬N.PPT) ∧
    (0 < P ((process N).prod (Hκ κ)) E ↔ ¬N.PPT) := by
  have H := physical_alphabet N hk h
  constructor
  · refine ⟨fun hp ht => hp.ne ((product_zero N hk h ht).1.2 E).symm,fun ht => ?_⟩
    exact H.quantum (Strength.finite_code hk N h ht he).ent
  · refine ⟨fun hp ht => hp.ne ((product_zero N hk h ht).2.2 E).symm,fun ht => ?_⟩
    exact H.private_positive (Private.private_of_quantum (Strength.finite_code hk N h ht he))

theorem universal_quantum (hk : 0 < κ) (h : N.CP) (he : 0 < E) :
    0 < Q ((process N).prod (Hκ κ)) E ↔ ¬N.PPT :=
  (universal_all_kappa N hk h he).1

theorem universal_private (hk : 0 < κ) (h : N.CP) (he : 0 < E) :
    0 < P ((process N).prod (Hκ κ)) E ↔ ¬N.PPT :=
  (universal_all_kappa N hk h he).2

end GaussianActivation.Boson
end
