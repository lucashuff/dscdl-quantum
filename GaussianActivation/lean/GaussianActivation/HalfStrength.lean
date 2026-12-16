module

public import GaussianActivation.PhysicalRead

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson
open Receiver
open scoped ENNReal

/-- Orthogonal coherent projection with a separate discard outcome,
a decoder on every joint bosonic input with arbitrary reference. -/
def Receiver.Chart.decoder {Y : System} {J : Type} [Fintype J] {p : J → Point}
    (T : Chart Y) (U : Frame (Fixed.probes p)) : Decoder Y (Option U.Idx) where
  read := (readout U).comp T.pull
  tp f := by
    change (∑ i, readout U (T.pull f) i i) = _
    rw [read_trace]
    change f (T.put 0) = _
    rw [T.zero]
  cp {Z} {L} f hf := by
    refine ⟨T.read_cont U hf (Z.prod Y).unit_phase,?_⟩
    intro I _ a z
    exact T.pos U hf a z

theorem helper_implements : Implements helper Fixed.alphabet := by
  intro D c h
  cases h with
  | ordinary h => exact ordinary Fixed.H axes axes _ _ h
  | @compressed L J _ _ w hw r p S _ =>
    exact Lab.realize S ((Lab.chart (Lab.testScale_pos hw)).decoder S.B) (fun _ => rfl)

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] (N : Gaussian A B)

theorem product_implements (h : N.CP) : Implements ((process N).prod helper) N.withHelper := by
  let : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  exact (ordinary N _ _).parallel helper_implements (valid _ _ _ h) helper_valid
    (vacuum _) (vacuum axes)

/-- Direct operational half-strength result from the two-level proof. -/
theorem half_strength (h : N.CP) {E : ℝ} (he : 0 < E) :
    (0 < Q ((process N).prod helper) E ↔ ¬N.PPT) ∧
    (0 < P ((process N).prod helper) E ↔ ¬N.PPT) := by
  let : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  have hm := product_implements N h
  refine ⟨⟨fun hp ht => ?_,fun ht => hm.quantum ((N.universal_ent h he).mpr ht)⟩,
    ⟨fun hp ht => ?_,fun ht => hm.private_positive ((N.private_universal h he).mpr ht)⟩⟩
  · exact hp.ne ((fixed_zero N _ _ h ht).1.2 E).symm
  · exact hp.ne ((fixed_zero N _ _ h ht).2.2 E).symm

end GaussianActivation.Boson
end
