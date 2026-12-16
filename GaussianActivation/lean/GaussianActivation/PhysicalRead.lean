module

public import GaussianActivation.ProbeValue

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson.Lab
open Fixed Receiver Matrix WaveSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder

def pick (w : ℝ) (r s : Point) (x : Receiver.Phase) :=
  helper.act (letter w r s) (view w x)

theorem pick_value {w : ℝ} (hw : 0 < w) (r s a b : Point) :
    unitRead a b (pick w r s) =
      ((amp (ratio w) r a * amp (ratio w) s b *
        coherent (env (ratio w) (shiftD w) r a) (env (ratio w) (shiftD w) s b):ℝ):ℂ) := by
  have h := helper_valid.apply (letter_normal hw ![r,s])
  have hu (x y : Modes) : ‖Port.phase x y‖ = 1 := by rw [phase_value,cocycle_norm]
  obtain ⟨C,hC⟩ := h.bounded hu 0 1
  have hc : Continuous (pick w r s) :=
    (h.cont 0 1).comp ((view w).continuous_of_finiteDimensional)
  rw [unit_exact a b hc ⟨C,fun x => hC (view w x)⟩,
    show pick w r s = outgoing w r s from funext (physical hw _ _),integral_value hw]

variable {L J : Type} [Fintype L] [Fintype J] {w : ℝ}
  {hw : 0 < w} {r : L → Point} {p : J → Point} (S : Setup hw r p) [Nonempty S.A.Idx]

set_option maxHeartbeats 950000 in
lemma some_entry (a d : L) (i j : S.B.Idx) :
    entry S.B (pick w (r a) (r d)) i j =
      choi (fun k => S.cut.K k * S.A.X) (a,some i) (d,some j) := by
  rw [Flag.retained_ip S.A S.B S.cut,Flag.retained_eq,Flag.retained_eq,combine_ip]
  simp only [entry,Complex.conj_conj,pick_value hw,S.physical_ip]

omit [Fintype L] in
lemma pick_zero (hw : 0 < w) (a d : L) : pick w (r a) (r d) 0 = input w r a d := by
  rw [pick,map_zero,helper,action]
  simpa [input] using letter_zero hw (r a) (r d)

set_option maxHeartbeats 950000 in
lemma flagged_eq (a d : L) (i j : Option S.B.Idx) :
    readout S.B (pick w (r a) (r d)) i j =
      choi (fun k => S.cut.K k * S.A.X) (a,i) (d,j) := by
  change flagged _ _ _ _ = _
  cases i <;> cases j
  · have h := Flag.trace_choi S.cut.tp_K S.A.X a d
    rw [Fintype.sum_option,S.A.gram] at h
    simp only [flagged,of_apply,some_entry S,pick_zero hw]
    exact sub_eq_iff_eq_add.mpr h.symm
  · exact (Flag.separated S.A S.B S.cut a d _).2.symm
  · exact (Flag.separated S.A S.B S.cut a d _).1.symm
  · exact some_entry S _ _ _ _

end GaussianActivation.Boson.Lab

namespace GaussianActivation.Boson.Lab
open Fixed Receiver Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {L J : Type} [Fintype L] [Fintype J] {w : ℝ}
  {hw : 0 < w} {r : L → Point} {p : J → Point} (S : Setup hw r p)
  [Nonempty S.A.Idx]

set_option maxHeartbeats 750000 in
theorem realize (R : Decoder Port (Option S.B.Idx))
    (h : ∀ f, R.read f = readout S.B (fun x => f (view w x))) :
    Gate helper S.trial (S.A.cost (energy w r)) := by
  let f : Family Port L := fun i j x => letter w (r i) (r j) x
  have h0 : ∀ i j, f i j 0 = input w r i j := fun i j => letter_zero hw _ _
  have he : ∀ i j, HasEnergy Port (f i j) (energy w r i j) := fun i j => letter_energy hw _ _
  have hk : R.output (helper.run f) = choi (fun k => S.cut.K k * S.A.X) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    change R.read _ a b = _
    rw [h]
    exact flagged_eq S i j a b
  refine ⟨prepare S.A.Y f,_,R,(letter_normal hw r).prepare S.A.Y,prepare_zero S.A h0,
    prep_energy he S.A.Y,ceiling_allowance _,?_⟩
  rw [Decoder.prepare_choi,hk,← prep_choi]
  simp only [Matrix.mul_assoc,S.A.full,Matrix.mul_one]

end GaussianActivation.Boson.Lab
end
