module

public import GaussianActivation.Apparatus

@[expose] public section
noncomputable section

namespace GaussianActivation.Strength
open Fixed Boson Boson.Receiver Boson.Lab Matrix WaveSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {L J : Type} [Fintype L] [Fintype J] {κ w : ℝ} {hk : 0 < κ}
  {hw : 0 < w} {r : L → Point} {p : J → Point} (S : Setup hk hw r p) [Nonempty S.A.Idx]

set_option maxHeartbeats 950000 in
lemma some_entry (a d : L) (i j : S.B.Idx) :
    entry S.B (pick κ w (r a) (r d)) i j =
      choi (fun k => S.cut.K k * S.A.X) (a,some i) (d,some j) := by
  rw [Flag.retained_ip S.A S.B S.cut,Flag.retained_eq,Flag.retained_eq,combine_ip]
  simp only [entry,Complex.conj_conj,pick_value hk hw,S.physical_ip]

omit [Fintype L] in
lemma pick_zero (hw : 0 < w) (a d : L) : pick κ w (r a) (r d) 0 = input w (label κ w ∘ r) a d := by
  rw [pick,map_zero,wire,action]
  simpa [input] using Lab.letter_zero hw (label κ w (r a)) (label κ w (r d))

set_option maxHeartbeats 950000 in
lemma flagged_eq (a d : L) (i j : Option S.B.Idx) :
    readout S.B (pick κ w (r a) (r d)) i j =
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

end GaussianActivation.Strength
end
