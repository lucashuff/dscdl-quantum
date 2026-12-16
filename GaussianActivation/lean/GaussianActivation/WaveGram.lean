module

public import GaussianActivation.Contractions

@[expose] public section
noncomputable section

namespace GaussianActivation.Strength
open Fixed Matrix
open scoped ComplexOrder ComplexConjugate InnerProductSpace Kronecker
variable {κ w : ℝ}

def outputPacket (hk : 0 < κ) (hw : 0 < w) (r : Point) : Fixed.Packet :=
  ⟨z κ w,r,act (D κ w) r,by linarith only [(z_range hk hw).1],(z_range hk hw).2⟩

lemma contracted (hk : 0 < κ) (hw : 0 < w) (x y r : Point) :
    packetGram (dyadPacket x y) (outputPacket hk hw r) =
      amp (z κ w) r x * coherent y (env (z κ w) (D κ w) r x) := by
  obtain ⟨hz,hu⟩ := z_range hk hw
  simp only [packetGram,dyadPacket,outputPacket,neg_zero]
  rw [mixed_plane (by linarith) hu,
    mixed_plane (show -1 < -z κ w by linarith) (by linarith),amp,coherent,
    mul_mul_mul_comm,← Real.exp_add,mul_assoc (q0 _),← Real.exp_add]
  congr 1
  · unfold q0; ring
  · congr 1
    simp [env,q0,sq]
    ring

lemma output_gram (hk : 0 < κ) (hw : 0 < w) (r s : Point) :
    packetGram (outputPacket hk hw r) (outputPacket hk hw s) = inputOverlap κ w r s := by
  obtain ⟨hz,hu⟩ := z_range hk hw
  have hp : 0 < width (z κ w) := div_pos (by linarith) (by linarith)
  have hq : 0 < width (-z κ w) := div_pos (by linarith) (by linarith)
  simp only [packetGram,outputPacket]
  rw [same_plane hp,same_plane hq,mul_mul_mul_comm,← Real.exp_add,← mul_div_mul_comm]
  have ht : width (z κ w)*width (-z κ w) = 1 := by
    rw [(width_form hz hu).1,(width_form hz hu).2,mul_comm,← sq_sub_sq,pure hz hu]
  rw [ht,mul_one,div_one,one_mul,inputOverlap,← overlap_scale hk hw,
    (width_form hz hu).1,(width_form hz hu).2]
  congr 1
  generalize z κ w = zz
  generalize D κ w = DD
  simp [sq,act_fst,act_snd]
  ring

end GaussianActivation.Strength
end
