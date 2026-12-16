module

public import GaussianActivation.KeySimulation

@[expose] public section
noncomputable section

namespace GaussianActivation.OneWay
open Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {X Y : System}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {R : Regular (X.prod Y) H} {v : H} {f : (X.prod Y).V → ℂ}
    {g : ((X.prod Y).prod Y.opp).V → ℂ} {D : Type} [Fintype D]

variable {d : ℕ} {T : Type} [Fintype T]

/-- A local finite instrument. The operators include the square roots
of the effects of a sender POVM. Multiple branches with the same
public value are collected by the joint key and transcript effect. -/
structure Instrument (R : Regular (X.prod Y) H) (d : ℕ) (T : Type) [Fintype T] where
  op : Fin d → T → H →L[ℂ] H
  local_op : ∀ Q, Commutes R.left Q → ∀ i t w, op i t (Q w) = Q (op i t w)
  total : ∀ a b, ∑ i, ∑ t, ⟪op i t a,op i t b⟫_ℂ = ⟪a,b⟫_ℂ

/-- A subnormalized vector per outcome. The only constraint on the
ensemble is no signalling to the receiver and purifier jointly. -/
structure Branches (R : Regular (X.prod Y) H) (v : H) (d : ℕ) (T : Type) [Fintype T] where
  w : Fin d → T → H
  unchanged : ∀ Q, Commutes R.left Q →
    ∑ i, ∑ t, ⟪w i t,Q (w i t)⟫_ℂ = ⟪v,Q v⟫_ℂ

def Instrument.branches (A : Instrument R d T) (v : H) : Branches R v d T where
  w i t := A.op i t v
  unchanged Q hq := by
    simpa only [A.local_op Q hq] using A.total v (Q v)

namespace Branches
variable (A : Branches R v d T)

lemma mass (hv : ‖v‖ = 1) : ∑ i, ∑ t, ‖A.w i t‖ ^ 2 = 1 := by
  have he := A.unchanged (ContinuousLinearMap.id ℂ H) (fun _ _ => rfl)
  simpa only [ContinuousLinearMap.id_apply,ip_square,hv,one_pow,Complex.re_sum,Complex.ofReal_re]
    using congrArg Complex.re he

lemma supported (C : Support R.left v) (i : Fin d) (t : T) : C.unused (A.w i t) = 0 := by
  have hu := A.unchanged C.unused C.local_op
  simp only [C.square,C.zero,inner_zero_right,ip_square] at hu
  have he : ∑ k, ∑ s, ‖C.unused (A.w k s)‖ ^ 2 = 0 := by
    simpa only [Complex.re_sum,Complex.ofReal_re,Complex.zero_re] using congrArg Complex.re hu
  have hn (k : Fin d) (s : T) : 0 ≤ ‖C.unused (A.w k s)‖ ^ 2 := sq_nonneg _
  have hb := (Finset.single_le_sum (f := fun k => ∑ s, ‖C.unused (A.w k s)‖ ^ 2)
    (fun k _ => Finset.sum_nonneg (fun s _ => hn k s)) (Finset.mem_univ i)).trans_eq he
  have hi := (Finset.single_le_sum (f := fun s => ‖C.unused (A.w i s)‖ ^ 2)
    (fun s _ => hn i s) (Finset.mem_univ t)).trans hb
  exact norm_eq_zero.mp (by nlinarith only [hi])

/-- Real transcript and purifier marginal, with only the key replaced. -/
def ideal (P : Fin d → T → Effect R) : ℝ :=
  (∑ i, ∑ t, ∑ j, (P j t).eval (A.w i t)) / (d : ℝ)

def secret (δ : ℝ) : Prop :=
  ∀ P : Fin d → T → Effect R, ∑ i, ∑ t, (P i t).eval (A.w i t) ≤ A.ideal P + δ

def success (B : T → Decoder Y (Fin d)) := ∑ i, ∑ t, prob R (B t) i (A.w i t)

theorem ideal_povm (hv : ‖v‖ = 1) (P : T → POVM R (Fin d)) :
    A.ideal (fun i t => (P t).test i) = 1 / (d : ℝ) := by
  simp only [ideal,POVM.mass,A.mass hv]

end Branches

/-- Exact equality for every key, transcript and guess. There is one
POVM per transcript, independent of the sender's hidden outcome. -/
theorem Extends.finite_simulation [CompleteSpace H] (h : Extends X Y f g)
    (hx : Law X) (hy : Law Y) (hv : Purifies R v f) (A : Branches R v d T)
    (B : T → Decoder Y (Fin d)) :
    ∃ P : T → POVM R (Fin d), ∀ i t j,
      ((P t).test j).eval (A.w i t) = prob R (B t) j (A.w i t) := by
  have hl : Purifies R.left v (fun x => f (x,0)) := ⟨hv.unit,fun x => hv.coeff (x,0)⟩
  obtain ⟨C⟩ := hl.support hx
  obtain ⟨P,hp⟩ := h.measurements hx hy hv C B
  exact ⟨P,fun i t j => hp _ (A.supported C i t) t j⟩

theorem Extends.finite_bound [CompleteSpace H] (h : Extends X Y f g)
    (hx : Law X) (hy : Law Y) (hv : Purifies R v f) (A : Branches R v d T)
    (B : T → Decoder Y (Fin d)) {δ : ℝ} (hs : A.secret δ) :
    A.success B ≤ 1 / (d : ℝ) + δ := by
  obtain ⟨P,hp⟩ := h.finite_simulation hx hy hv A B
  have he := hs (fun i t => (P t).test i)
  rw [A.ideal_povm hv.unit] at he
  simpa only [Branches.success,hp] using he

end GaussianActivation.OneWay
end
