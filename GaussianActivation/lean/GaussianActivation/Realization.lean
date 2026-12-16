module

public import GaussianActivation.Discard

@[expose] public section
noncomputable section

namespace GaussianActivation.Strength
open Fixed Boson Boson.Receiver Boson.Lab Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {L J : Type} [Fintype L] [Fintype J] {κ w : ℝ} {hk : 0 < κ}
  {hw : 0 < w} {r : L → Point} {p : J → Point} (S : Setup hk hw r p)
  [Nonempty S.A.Idx]

set_option maxHeartbeats 750000 in
theorem realize (R : Decoder Port (Option S.B.Idx))
    (h : ∀ f, R.read f = readout S.B (fun x => f (view κ w x))) :
    Gate (wire κ) S.trial (S.A.cost (energy w (label κ w ∘ r))) := by
  let f : Family Port L := fun i j x => Lab.letter w (label κ w (r i)) (label κ w (r j)) x
  have h0 : ∀ i j, f i j 0 = input w (label κ w ∘ r) i j := fun i j => letter_zero hw _ _
  have he : ∀ i j, HasEnergy Port (f i j) (energy w (label κ w ∘ r) i j) := fun i j => letter_energy hw _ _
  have hkR : R.output ((wire κ).run f) = choi (fun k => S.cut.K k * S.A.X) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    change R.read _ a b = _
    rw [h]
    exact flagged_eq S i j a b
  refine ⟨prepare S.A.Y f,_,R,(Lab.letter_normal hw (label κ w ∘ r)).prepare S.A.Y,prepare_zero S.A h0,
    prep_energy he S.A.Y,ceiling_allowance _,?_⟩
  rw [Decoder.prepare_choi,hkR,← prep_choi]
  simp only [Matrix.mul_assoc,S.A.full,Matrix.mul_one]

end GaussianActivation.Strength
end
