module

public import GaussianActivationFull.PurifiedInformation

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {n d : ℕ} {c : Option ℝ} {ε : ℝ}

def Layout.exchange (X Y : System) : Layout (X.prod Y) (Y.prod X) where
  point := Prod.swap
  cont := continuous_swap
  sub _ _ := rfl
  phase _ _ := mul_comm _ _
  axes := Equiv.sumComm _ _
  line i _ := by
    change X.Axis ⊕ Y.Axis at i
    cases i <;> rfl

theorem Transfer.exchange (N : Wire X Y) (M : Wire Z W) : Transfer (N.prod M) (M.prod N) :=
  ⟨Layout.exchange _ _,Layout.exchange _ _,fun _ => ⟨rfl,mul_comm _ _⟩⟩

theorem Transfer.power (h : Transfer N M) (n : ℕ) :
    Transfer (Parallel.wire N n) (Parallel.wire M n) := by
  induction n with
  | zero => exact Transfer.refl _
  | succ n ih => exact ih.prod h

theorem Transfer.achievable (p : Purpose) (C : Modes X) (D : Modes Y)
    (F : Modes Z) (G : Modes W) (hv : N.Valid) (hm : M.Valid)
    (ht : Transfer N M) {r : ℝ} (h : p.achievable N c r) : p.achievable M c r := by
  obtain ⟨d,e,he,h,hr⟩ := h
  refine ⟨d,e,he,?_,hr⟩
  filter_upwards [h] with k hk
  obtain ⟨h0,hd,A,B,L,hl,hg⟩ := hk
  obtain ⟨⟨a⟩,⟨b⟩⟩ := Modes.grouped C D hl
  exact ⟨h0,hd,_,_,_,Parallel.block M k,(p.physical (Parallel.modes F k) (Parallel.modes G k)
    ((Parallel.block M k).valid hm) hd).mp ((ht.power k).codes p
    (Parallel.fixed_order p hl ((p.physical a b (hl.valid hv) hd).mpr hg)))⟩

theorem exchange_capacity (p : Purpose) (C : Modes X) (D : Modes Y)
    (F : Modes Z) (G : Modes W) (hv : N.Valid) (hm : M.Valid) (c : Option ℝ) :
    p.supremum (N.prod M) c = p.supremum (M.prod N) c := by
  have he : p.achievable (N.prod M) c = p.achievable (M.prod N) c :=
    funext fun _ => propext
    ⟨(Transfer.exchange N M).achievable p (C.prod F) (D.prod G) (F.prod C) (G.prod D)
        (hv.prod hm) (hm.prod hv),
      (Transfer.exchange M N).achievable p (F.prod C) (G.prod D) (C.prod F) (D.prod G)
        (hm.prod hv) (hv.prod hm)⟩
  unfold Purpose.supremum
  rw [he]

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder TraceTopology MatrixOrder ENNReal

variable {X Y Z W U V : System} {I J L : Type}
    {N : Wire X Y} {M : Wire Z W} {R : Wire U V}
    {n d : ℕ} {c : Option ℝ} {ε : ℝ}

namespace Parallel

variable (C : Modes X) (D : Modes Y) (F : Modes Z) (G : Modes W)
    {T : Process C D} {S : Process F G}
    {E κ τ η y : ℝ}

theorem exchange_order (p : Purpose) (hv : N.Valid) (hm : M.Valid)
    (hT : IsAction C.chart D.chart N T.T) (hS : IsAction F.chart G.chart M S.T)
    (c : Option ℝ) :
    jointCapacity p C D F G T S c = jointCapacity p F G C D S T c := by
  rw [jointCapacity,jointCapacity,tensor_capacity _ _ _ _ p hv hm hT hS,
    tensor_capacity _ _ _ _ p hm hv hS hT]
  exact exchange_capacity p C D F G hv hm c

theorem loss_ssy_equal (p : Purpose) (h : 0 < η) (hu : η < 1) :
    finite p (single.prod pairModes) (single.prod pairModes)
      (tensor single single pairModes pairModes (attenuator η h hu) ssy) =
    finite p (pairModes.prod single) (pairModes.prod single)
      (tensor pairModes pairModes single single (helper 1 one_pos) (attenuator η h hu)) := by
  refine iSup_congr fun E => ?_
  have hv := valid _ Loss.one Loss.one (Loss.loss_valid h hu)
  have hl : IsAction single.chart single.chart (channel (Loss.loss η) Loss.one Loss.one)
      (attenuator η h hu).T := realize_acts single single hv
  refine (tensor_capacity _ _ _ _ p hv smithSmolinYard_valid hl ssy_action _).trans ?_
  refine (Oscillator.same_budget single single hv p E.val).trans ?_
  exact (exchange_capacity p single single pairModes pairModes hv (Strength.wire_valid one_pos)
    _).trans (tensor_capacity _ _ _ _ p (Strength.wire_valid one_pos) hv
      (helper_action one_pos) hl _).symm

open Real in
theorem quantitative_ssy (h : 0 < η) (hu : η ≤ 1/2) :
    ENNReal.ofReal (exp (-1 - 3/(2*η) + η/2) / log 2) <
      finite .quantum (single.prod pairModes) (single.prod pairModes)
        (tensor single single pairModes pairModes (attenuator η h (by linarith)) ssy) := by
  rw [loss_ssy_equal .quantum h (by linarith),
    show -1 - 3/(2*η) + η/2 = -1 - 1/η - (1:ℝ)^2*(1-η^2)/(2*η) by field_simp; ring]
  exact quantitative_loss (by norm_num) le_rfl h hu

end Parallel

end GaussianActivation.Oscillator

end
