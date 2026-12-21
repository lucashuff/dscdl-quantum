module

public import GaussianActivationFull.TensorChannels

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {m n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Parallel

variable (C : Modes X) (D : Modes Y) (E : Modes Z) (F : Modes W)

def realize (N : Wire X Y) (h : N.Valid) : Process C D :=
  (channel_exists C.chart D.chart h).choose

lemma realize_acts (h : N.Valid) : IsAction C.chart D.chart N (realize C D N h).T :=
  (channel_exists C.chart D.chart h).choose_spec.1

def tensor (S : Process C D) (T : Process E F) : Process (C.prod E) (D.prod F) :=
  (tensor_exists C D E F S T).choose

theorem tensor_product (S : Process C D) (T : Process E F) :
    Product C D E F S T (tensor C D E F S T) := (tensor_exists C D E F S T).choose_spec.1

theorem tensor_capacity (p : Purpose) {S : Process C D} {T : Process E F}
    (hn : N.Valid) (hm : M.Valid) (hS : IsAction C.chart D.chart N S.T)
    (hT : IsAction E.chart F.chart M T.T) (b : Option ℝ) :
    capacity p (C.prod E) (D.prod F) (tensor C D E F S T) b = p.supremum (N.prod M) b :=
  capacity_eq _ _ _ (hn.prod hm) (tensor_acts C D E F hn hm hS hT
    (tensor_product C D E F S T)) _

def Zero (T : Process C D) := ∀ p b, capacity p C D T b = 0

lemma zero_iff {S : Process C D} (hn : N.Valid) (hS : IsAction C.chart D.chart N S.T) :
    Zero C D S ↔ vanishes N := by
  simp only [Zero,vanishes,capacity_eq _ C D hn hS]

end Parallel

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {m n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Parallel

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {E κ τ y : ℝ} (G : Gaussian A B)

def optical (h : G.CP) : Process (finiteModes A) (finiteModes B) :=
  realize _ _ (process G) (process_valid h)

theorem optical_action (h : G.CP) :
    IsAction (finiteModes A).chart (finiteModes B).chart (process G) (optical G h).T :=
  realize_acts _ _ _

def helper (κ : ℝ) (hk : 0 < κ) : Process pairModes pairModes :=
  realize _ _ (Hκ κ) (Strength.wire_valid hk)

lemma helper_action (hk : 0 < κ) :
    IsAction pairModes.chart pairModes.chart (Hκ κ) (helper κ hk).T :=
  realize_acts _ _ _

def ssy : Process pairModes pairModes :=
  realize _ _ smithSmolinYard smithSmolinYard_valid

lemma ssy_action : IsAction pairModes.chart pairModes.chart smithSmolinYard ssy.T :=
  realize_acts _ _ _

theorem zero_helper (hk : 0 < κ) : Zero pairModes pairModes (helper κ hk) :=
  (zero_iff _ _ (Strength.wire_valid hk) (helper_action hk)).mpr (helper_vanishes hk)

theorem zero_ssy : Zero pairModes pairModes ssy :=
  (zero_iff _ _ smithSmolinYard_valid ssy_action).mpr
    ((Oscillator.zero_iff pairModes pairModes smithSmolinYard_valid).mpr smithSmolinYard_zero)

theorem zero_ppt (h : G.CP) (ht : G.PPT) :
    Zero (finiteModes A) (finiteModes B) (optical G h) :=
  (zero_iff _ _ (process_valid h) (optical_action G h)).mpr (ppt_zero G h ht)

end Parallel

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {m n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Parallel

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {E κ τ y : ℝ} (G : Gaussian A B)

def jointCapacity (p : Purpose) (C : Modes X) (D : Modes Y) (F : Modes Z) (G : Modes W)
    (S : Process C D) (T : Process F G) (b : Option ℝ) :=
  capacity p (C.prod F) (D.prod G) (tensor C D F G S T) b

/-- Both capacities, for the actual tensor product of the trace-class
maps, with the same budget in the forward and reverse implications. -/
theorem universal (h : G.CP) (hk : 0 < κ) (he : 0 < E) (p : Purpose) :
    0 < jointCapacity p (finiteModes A) (finiteModes B) pairModes pairModes
      (optical G h) (helper κ hk) (some E) ↔ ¬ G.PPT :=
  (iff_of_eq (congrArg (0 < ·) (tensor_capacity _ _ _ _ _ (process_valid h)
    (Strength.wire_valid hk) (optical_action G h) (helper_action hk) _))).trans
    (Oscillator.universal G h hk he p)

theorem universal_physical (h : G.CP) (hk : 0 < κ) (he : 0 < E) (p : Purpose)
    (b : HilbertBasis J ℂ (finiteModes B).chart.Space) :
    0 < jointCapacity p (finiteModes A) (finiteModes B) pairModes pairModes
      (optical G h) (helper κ hk) (some E) ↔ ¬ CP ((trans b).comp (optical G h).T) :=
  (iff_of_eq (congrArg (0 < ·) (tensor_capacity _ _ _ _ _ (process_valid h)
    (Strength.wire_valid hk) (optical_action G h) (helper_action hk) _))).trans
    (universal_operator G _ (optical_action G h) b hk he p)

theorem universal_ssy (h : G.CP) (he : 0 < E) (p : Purpose) :
    0 < jointCapacity p (finiteModes A) (finiteModes B) pairModes pairModes
      (optical G h) ssy (some E) ↔ ¬ G.PPT :=
  (iff_of_eq (congrArg (0 < ·) (tensor_capacity _ _ _ _ _ (process_valid h)
    smithSmolinYard_valid (optical_action G h) ssy_action _))).trans
    (Oscillator.universal_ssy G h he p)

theorem same_budget (h : G.CP) (p : Purpose) (E : ℝ) :
    jointCapacity p (finiteModes A) (finiteModes B) pairModes pairModes
      (optical G h) ssy (some E) = jointCapacity p (finiteModes A) (finiteModes B)
      pairModes pairModes (optical G h) (helper 1 one_pos) (some E) := by
  unfold jointCapacity
  rw [tensor_capacity _ _ _ _ _ (process_valid h) smithSmolinYard_valid
    (optical_action G h) ssy_action,
    tensor_capacity _ _ _ _ _ (process_valid h) (Strength.wire_valid one_pos)
      (optical_action G h) (helper_action one_pos)]
  exact Oscillator.same_budget (finiteModes A) (finiteModes B) (process_valid h) p E

end Parallel

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {m n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Parallel

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {E κ τ y : ℝ} (G : Gaussian A B)

def Activates (C : Modes X) (D : Modes Y) (F : Modes Z) (G : Modes W)
    (S : Process C D) (T : Process F G) (E : ℝ) : Prop :=
  Zero C D S ∧ Zero F G T ∧ ∀ p, 0 < jointCapacity p C D F G S T (some E)

theorem activates_iff (C : Modes X) (D : Modes Y) (F : Modes Z) (G : Modes W)
    {S : Process C D} {T : Process F G} (h : N.Valid) (k : M.Valid)
    (hs : IsAction C.chart D.chart N S.T) (ht : IsAction F.chart G.chart M T.T) :
    Activates C D F G S T E ↔ activates N M E := by
  simp only [Activates,activates,zero_iff C D h hs,zero_iff F G k ht,jointCapacity,
    tensor_capacity C D F G _ h k hs ht]

/-- Includes additive noise, the amplifier region, their shared
boundary, every positive strength and the original SSY map. -/
theorem zoo (hk : 0 < κ) (ht : 1 ≤ τ) (hy : τ ≤ y) (hu : y < 1+τ) (he : 0 < E) :
    let T := optical (GaussianActivation.phase τ y) (Phase.valid ht hy)
    Activates (finiteModes ℂ) (finiteModes ℂ) pairModes pairModes T (helper κ hk) E ∧
    Activates (finiteModes ℂ) (finiteModes ℂ) pairModes pairModes T ssy E := by
  have h := process_valid (Phase.valid ht hy)
  have ha := optical_action _ (Phase.valid ht hy)
  have hz := Oscillator.zoo hk ht hy hu he
  exact ⟨(activates_iff _ _ _ _ h (Strength.wire_valid hk) ha (helper_action hk)).mpr hz.1,
    (activates_iff _ _ _ _ h smithSmolinYard_valid ha ssy_action).mpr hz.2⟩

end Parallel

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {m n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Parallel

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {E κ τ y : ℝ} (G : Gaussian A B)

def perturbed (D : Sensitivity.Noise Fixed.Modes) (κ : ℝ) (hk : 0 < κ) (t : ℝ) :=
  realize pairModes pairModes (Sensitivity.helper D κ t) (Sensitivity.helper_valid D hk t)

theorem added_noise (D : Sensitivity.Noise Fixed.Modes) (hk : 0 < κ)
    (h : G.CP) (ht : ¬G.PPT) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t < δ →
      (D.add (Strength.H κ) t).CP ∧ (D.add (Strength.H κ) t).PPT ∧
      Zero pairModes pairModes (perturbed D κ hk t) ∧
        ∀ E : ℝ, 0 < E → ∀ p : Purpose,
          0 < jointCapacity p (finiteModes A) (finiteModes B) pairModes pairModes
            (optical G h) (perturbed D κ hk t) (some E) := by
  obtain ⟨δ,hd,hh⟩ := Sensitivity.added_noise G D hk h ht
  refine ⟨δ,hd,fun t ht he => ?_⟩
  obtain ⟨hp,hq,hz,ha⟩ := hh t ht he
  have hv := Sensitivity.helper_valid D hk t
  have hu := realize_acts pairModes pairModes hv
  exact ⟨hp,hq,(zero_iff _ _ hv hu).mpr hz,fun E hE p =>
    (ha E hE p).trans_eq (tensor_capacity _ _ _ _ p (process_valid h) hv (optical_action G h) hu _).symm⟩

def single := Modes.standard Loss.one

def attenuator (η : ℝ) (h : 0 < η) (hu : η < 1) :=
  realize single single (channel (Loss.loss η) Loss.one Loss.one)
    (valid _ _ _ (Loss.loss_valid h hu))

open Real in
theorem quantitative_loss {η : ℝ} (hk : 1/2 ≤ κ) (hk' : κ ≤ 1) (h : 0 < η) (hu : η ≤ 1/2) :
    ENNReal.ofReal (exp (-1 - 1/η - κ^2*(1-η^2)/(2*η)) / log 2) <
      finite .quantum (pairModes.prod single) (pairModes.prod single)
        (tensor pairModes pairModes single single (helper κ (by linarith))
          (attenuator η h (by linarith))) := by
  have h0 : 0 < κ := by linarith
  have h1 : η < 1 := by linarith
  have hv := valid _ Loss.one Loss.one (Loss.loss_valid h h1)
  have ht := tensor_product pairModes pairModes single single (helper κ h0) (attenuator η h h1)
  have ha := tensor_acts _ _ _ _ (Strength.wire_valid h0) hv
    (helper_action h0) (realize_acts single single hv) ht
  exact (Loss.quantitative_loss hk hk' h hu).trans_eq
    (finite_eq .quantum _ _ (Loss.wire_valid h0 h h1) ha).symm

end Parallel

end GaussianActivation.Oscillator

end
