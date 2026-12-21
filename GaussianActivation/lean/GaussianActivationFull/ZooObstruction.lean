module

public import GaussianActivationFull.BellOperator

@[expose] public section
noncomputable section

namespace GaussianActivation.GaussianInputs
open Boson Oscillator Oscillator.Parallel Oscillator.Quadrature Williamson
open scoped InnerProductSpace ComplexOrder ENNReal
attribute [local instance] InnerProductSpace.complexToReal

variable {X Y S T : System} (C : Modes X) (D : Modes Y) (G : Modes S) (H : Modes T)
    {R : Gaussian C.A D.A} {P : Gaussian G.A H.A}
    {L : Process C D} {J : Process G H}
    {κ τ y E : ℝ}

theorem Ordered.sign (h : Ordered C D L) {ρ : Trace C.chart.Space}
    (hρ : GaussianLaw C.chart ρ) :
    ∃! s : ℝ, Information L ρ s ∧ s ≤ 0 := by
  obtain ⟨W,d,hw,hρ⟩ := hρ
  have hc := hρ.uncertainty C.chart hw
  obtain ⟨σ,⟨hσ,_,hh⟩,_⟩ := h.1 W hc d
  rwa [(gaussian_exists C.chart hc d).unique hρ hσ]

theorem Ordered.physical (h : Ordered C D L)
    {ρ σ : Trace C.chart.Space} {W V : Cross C.A} {a b : C.A →ₗ[ℝ] ℝ}
    (hρ : GaussianLaw C.chart ρ) (hσ : GaussianLaw C.chart σ)
    (hw : Moments C.chart ρ W a) (hv : Moments C.chart σ V b)
    (hle : ∀ x, W x x ≤ V x x) :
    ∃ s t, Information L ρ s ∧ Information L σ t ∧ t ≤ s ∧ s ≤ 0 := by
  obtain ⟨s,⟨hs,hn⟩,_⟩ := h.sign C D hρ
  obtain ⟨t,⟨ht,_⟩,_⟩ := h.sign C D hσ
  obtain ⟨hsw,ha⟩ := (gaussian_iff _).mp ⟨hρ,hw⟩
  obtain ⟨hsv,hb⟩ := (gaussian_iff _).mp ⟨hσ,hv⟩
  exact ⟨s,t,hs,ht,h.2 W V hsw hsv a b ρ σ s t ha hb hle hs ht,hn⟩

/-- Theorem 7 with physical Gaussian channel data and no preassigned
entropy, dilation, or information witnesses. -/
theorem operator_product (h : Factors R) (hL : GaussianAction C.chart D.chart R L) :
    Ordered C D L ∧ ∀ n, ∃! J, Power C D L n J ∧
        Ordered (Parallel.modes C n) (Parallel.modes D n) J := by
  let : FiniteDimensional ℂ C.A := Module.Finite.of_restrictScalars_finite ℝ ℂ C.A
  have he := (action_iff C.chart D.chart R L).mpr hL
  exact ⟨ordered C D h he,block_obstruction C D h he⟩

def AllPowers (L : Process C D) : Prop :=
  Ordered C D L ∧ ∀ n, ∃! J, Power C D L n J ∧
    Ordered (Parallel.modes C n) (Parallel.modes D n) J

theorem alongside (h : Factors R) (p : Factors P)
    (hL : Acts C.chart D.chart R L) (hJ : Acts G.chart H.chart P J) :
    AllPowers (C.prod G) (D.prod H) (tensor C D G H L J) := by
  have ht := box_product C D G H h.good.cp p.good.cp hL hJ (tensor_product _ _ _ _ _ _)
  exact ⟨ordered _ _ (h.parallel p) ht,block_obstruction _ _ (h.parallel p) ht⟩

end GaussianActivation.GaussianInputs

namespace GaussianActivation.GaussianInputs
open Boson Oscillator Oscillator.Parallel Oscillator.Quadrature Williamson
open scoped InnerProductSpace ComplexOrder ENNReal
attribute [local instance] InnerProductSpace.complexToReal

variable {X Y S T : System} (C : Modes X) (D : Modes Y) (G : Modes S) (H : Modes T)
    {R : Gaussian C.A D.A} {P : Gaussian G.A H.A}
    {L : Process C D} {J : Process G H}
    {κ τ y E : ℝ}

theorem optical_acts {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    (N : Gaussian A B) (h : N.CP) :
    Acts (finiteModes A).chart (finiteModes B).chart N (optical N h) :=
  (acts_iff (stdOrthonormalBasis ℂ A) (stdOrthonormalBasis ℂ B)).mpr (optical_action N h)

lemma helper_acts (hk : 0 < κ) :
    Acts pairModes.chart pairModes.chart (Strength.H κ) (helper κ hk) :=
  (acts_iff Boson.axes Boson.axes).mpr (helper_action hk)

lemma ssy_acts :
    Acts pairModes.chart pairModes.chart SSY.channel ssy :=
  (acts_iff Boson.axes Boson.axes).mpr ssy_action

theorem phase_obstruction (hk : 0 < κ) (ht : 1 ≤ τ) (hy : τ ≤ y) :
    let U := finiteModes ℂ
    let L := optical (GaussianActivation.phase τ y) (Phase.valid ht hy)
    AllPowers (U.prod pairModes) (U.prod pairModes) (tensor U U pairModes pairModes L (helper κ hk)) ∧
    AllPowers (U.prod pairModes) (U.prod pairModes) (tensor U U pairModes pairModes L ssy) := by
  have hh := Factors.phaseFactor ht hy
  have ha := optical_acts _ (Phase.valid ht hy)
  exact ⟨alongside (finiteModes ℂ) (finiteModes ℂ) pairModes pairModes hh
      (.ppt (Strength.cp hk) (Strength.ppt hk)) ha (helper_acts hk),
    alongside (finiteModes ℂ) (finiteModes ℂ) pairModes pairModes hh
      (.ppt SSY.cp SSY.ppt) ha ssy_acts⟩

/-- Simultaneous unassisted activation and Gaussian-input obstruction
for additive noise and amplification, including the lower boundary. -/
theorem zoo (hk : 0 < κ) (ht : 1 ≤ τ) (hy : τ ≤ y) (hu : y < 1+τ) (he : 0 < E) :
    let U := finiteModes ℂ
    let L := optical (GaussianActivation.phase τ y) (Phase.valid ht hy)
    ∀ S : Process pairModes pairModes, S = helper κ hk ∨ S = ssy →
      Activates U U pairModes pairModes L S E ∧
      AllPowers (U.prod pairModes) (U.prod pairModes) (tensor U U pairModes pairModes L S) := by
  have hp := Parallel.zoo hk ht hy hu he
  have hq := phase_obstruction hk ht hy
  intro U L S h
  rcases h with rfl|rfl
  · exact ⟨hp.1,hq.1⟩
  exact ⟨hp.2,hq.2⟩

end GaussianActivation.GaussianInputs

end
