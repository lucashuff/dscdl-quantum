module

public import GaussianActivationFull.ExchangeBound

@[expose] public section
noncomputable section

namespace GaussianActivation.Truncation
open Boson Oscillator Oscillator.Tensor InnerProductSpace Filter Real
open scoped InnerProductSpace ComplexConjugate ComplexOrder Topology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]


theorem gate_rate {D : Device} {r t : ℝ} {X Y : System} {N : Wire X Y}
    (h : Gate N D t) (hc : Variance.Converse.achievable
      (fun n => Variance.Tensor.family (Fin n) D.K) r) :
    ∃ E : ℝ, 0 < E ∧ Rate (@QuantumCode) N E r := by
  refine ⟨max t 1,lt_of_lt_of_le one_pos (le_max_right _ _),fun ε he => ?_⟩
  have ht : Placed N D 1 t := ⟨_,_,_,.one,h⟩
  filter_upwards [hc (ε/2) (by positivity)] with n hn
  have hs : entSends (D.power n) n r ε := by
    have hp := worst_to_ent (D.power n) (show 0 ≤ ε/2 by positivity) hn
    rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hp
  obtain ⟨_,_,_,hb,hg⟩ := ht.power n
  obtain ⟨d,hd,hl,hq⟩ := hg.entanglement
    (mul_le_mul_of_nonneg_left (le_max_left t 1) (Nat.cast_nonneg n)) hs
  exact ⟨_,_,_,_,d,hb,by simp,hd,hl,hq⟩

end GaussianActivation.Truncation

namespace GaussianActivation.Truncation
open Boson Oscillator Oscillator.Tensor InnerProductSpace Filter Real
open scoped InnerProductSpace ComplexConjugate ComplexOrder Topology

variable {I J H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {X : System} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (C : Chart X F) (ax : Axes C)

variable {Y : System} {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℝ G] (D : Chart Y G)
    {N : Wire X Y} {L : Oscillator.Channel C.Space D.Space}

set_option maxHeartbeats 1000000 in
include ax in
theorem finite_rate (hL : IsAction C D N L.T)
    {ρ : Trace C.Space} {z x r y : ℝ}
    (hm : C.Mean ρ z) (hS : HasEntropy ρ x) (hI : Information L ρ y)
    (hr : 0 < r) (hgap : r * log 2 < y) :
    ∃ E : ℝ, 0 < E ∧ Rate (@QuantumCode) N E r := by
  classical
  obtain ⟨hρ,I,a,p,ha,hs⟩ := hS
  obtain ⟨_,R,_,d,V,w,t,hv,⟨_,J,b,q,hb,hq⟩,hc,rfl⟩ := hI
  rw [complement_basis d V b] at hc
  obtain ⟨he,T,c,e,hc,ht⟩ := hc
  let ε := (w-t-r*log 2)/5
  have hε : 0 < ε := by unfold ε; linarith
  have hp := ha.probability hρ
  have hf := fail_small L a b (ha.nonneg hρ.1) (ha.le_one hρ) hp.summable hs.summable hε
  obtain ⟨s,hs₁,hs₂⟩ := ((hq.eventually (lt_mem_nhds (sub_lt_self _ hε))).and hf).exists
  obtain ⟨δ,hd,hd'⟩ := small_entropy (Option s) hε
  obtain ⟨u,hu,hu₀,hu₁,hu₂⟩ := select (ha.nonneg hρ.1) hp (lt_min hε hd)
  have : Nonempty u := by
    by_contra hn
    have hv' : u = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i h => hn ⟨⟨i,h⟩⟩
    simp [hv'] at hu₀
  have ho : Orthonormal ℂ (fun i : u => a i) := a.orthonormal.comp _ Subtype.val_injective
  obtain ⟨P,hP,z',hg,hp'⟩ := spectral_gate C ax D hL _ ho
    (fun i => eigen_bounded C ax hρ ha hm (hu i i.property)) (scan b s)
  have hrec : Records L a b P := hp'
  have hpos (i : u) : 0 ≤ p i := ha.nonneg hρ.1 i
  have hdiag : (Variance.Entropy.diag (fun i : u => p i)).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => by change (0:ℂ) ≤ (p i:ℂ); exact_mod_cast hpos i)
  have hy := receiver_estimate hrec hP hρ ha hb hdiag hd' (lt_min_iff.mp hu₂).2
  have hx := exchange_estimate V hrec hP hρ ha hv hdiag he hc ht hu₁
  refine gate_rate hg (normalized hP hr hdiag ?_ ?_ ?_)
  · rwa [Finset.sum_coe_sort]
  · rwa [Finset.sum_coe_sort]
  unfold Variance.States.information
  change w - ε < ∑ i ∈ s, negMulLog (q i) at hs₁
  have hn := (lt_min_iff.mp hu₂).1
  linarith only [show 5*ε=w-t-r*log 2 by unfold ε; ring,hs₁,hs₂ u,hn,hy,hx,hε]

end GaussianActivation.Truncation

namespace GaussianActivation.Loss
open GaussianInputs Williamson Boson Oscillator Real
open scoped ComplexOrder ENNReal

attribute [local instance] InnerProductSpace.complexToReal

variable {κ η : ℝ}

theorem loss_rate (hk : 1/2 ≤ κ) (hk' : κ ≤ 1) (h : 0 < η) (hu : η ≤ 1/2) :
    ∃ r E : ℝ, 0 < E ∧ target κ η / log 2 < r ∧ Rate (@QuantumCode) (wire κ η) E r := by
  obtain ⟨L,hl,_⟩ := physical_device (show 0 < κ by linarith) h (by linarith)
  obtain ⟨hp,δ,d,ρ,s,hd,hd',hρ,hm,hi,ht⟩ := quantitative_input hk hk' h hu hl
  have h2 : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨r,hb,hr⟩ := exists_between (div_lt_div_of_pos_right ht h2)
  have hp' : 0 < r := (div_pos (exp_pos _) h2).trans hb
  have ha : IsAction chart chart (wire κ η) L.T :=
    (box_action (N := Strength.H κ) (M := loss η) axes axes one one).mp hl
  have he := spectral chart (input_physical _ (zero_lt_one.trans hd') hd.le) hρ
  obtain ⟨E,hE,hr'⟩ := Truncation.finite_rate chart threeAxes chart ha hm he hi hp'
    ((lt_div_iff₀ h2).mp hr)
  exact ⟨r,E,hE,hb,hr'⟩

end GaussianActivation.Loss

namespace GaussianActivation.Loss
open GaussianInputs Williamson Boson Oscillator Real
open scoped ComplexOrder ENNReal

attribute [local instance] InnerProductSpace.complexToReal

variable {κ η : ℝ}


/-- Quantitative pure-loss bound, with the rate in bits and the supremum over
all strictly positive finite per-use mean photon budgets. -/
theorem quantitative_loss (hk : 1/2 ≤ κ) (hk' : κ ≤ 1) (h : 0 < η) (hu : η ≤ 1/2) :
    ENNReal.ofReal (exp (-1 - 1/η - κ^2*(1-η^2)/(2*η)) / log 2) <
      Purpose.quantum.finite (wire κ η) := by
  obtain ⟨r,E,hE,hb,hr⟩ := loss_rate hk hk' h hu
  have hp : 0 < r := (div_pos (exp_pos _) (log_pos (by norm_num : (1:ℝ)<2))).trans hb
  have hl : ENNReal.ofReal r ≤ Boson.Q (wire κ η) E :=
    le_iSup (fun a : {r : ℝ // 0 < r ∧ Rate (@QuantumCode) (wire κ η) E r} =>
      ENNReal.ofReal a.val) ⟨r,hp,hr⟩
  let A := (Modes.standard Boson.axes).prod (Modes.standard one)
  have hw : Purpose.quantum.supremum (wire κ η) (some E) = Boson.Q (wire κ η) E :=
    Purpose.capacity_eq _ A A (wire_valid (by linarith) h (by linarith)) E
  rw [← hw] at hl
  have he : -1 - 1/η - κ^2*(1-η^2)/(2*η) = -(exponent κ η) := by unfold exponent; ring
  rw [he]
  exact ((ENNReal.ofReal_lt_ofReal_iff hp).mpr hb).trans_le
    (hl.trans (le_iSup (fun v : {e : ℝ // 0 < e} =>
      Purpose.quantum.supremum (wire κ η) (some v.val)) ⟨E,hE⟩))

end GaussianActivation.Loss

end
