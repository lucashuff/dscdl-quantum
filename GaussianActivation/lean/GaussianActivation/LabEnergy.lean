module

public import GaussianActivation.LabInput

@[expose] public section
noncomputable section
namespace GaussianActivation.Boson.Lab
open Fixed Receiver Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder

def linearTerm (w : ℝ) (r s : Point) (x : Modes) : ℂ :=
  ((-dotR (r-s) (p x)/(squeeze w*w) : ℝ) : ℂ) +
  ((dotR (r+s) (q x)/squeeze w : ℝ) : ℂ)*Complex.I

def quadraticTerm (w : ℝ) (x : Modes) : ℂ :=
  ((w*sq (q x)+sq (p x)/w : ℝ) : ℂ)

lemma letter_line {w : ℝ} (hw : 0 < w) (r s : Point) (x : Modes) :
    (fun t : ℝ => letter w r s (t • x)) =
      gaussianLine (inputOverlap w r s) (linearTerm w r s x) (quadraticTerm w x) := by
  funext t
  rw [letter_value hw,gaussianLine,linearTerm,quadraticTerm,osc,q_smul,p_smul,sq_smul,sq_smul]
  congr 2
  simp [dotR]
  ring

def axis : Fin 2 ⊕ Fin 2 → Modes :=
  Sum.elim Boson.axes (fun i => Complex.I • Boson.axes i)

lemma zeroAxis (r : Point) :
    dotR r (q (Boson.axes 0)) = r.1 ∧ dotR r (q (Boson.axes 1)) = r.2 := by
  simp [dotR,q,Boson.axes,EuclideanSpace.basisFun_apply]

lemma q_axis (i : Fin 2) : p (Boson.axes i) = 0 ∧ sq (q (Boson.axes i)) = 1 := by
  fin_cases i <;> simp [q,p,sq,Boson.axes,EuclideanSpace.basisFun_apply]

lemma i_axis (i : Fin 2) :
    q (Complex.I • Boson.axes i) = 0 ∧ p (Complex.I • Boson.axes i) = q (Boson.axes i) := by
  fin_cases i <;> simp [q,p,Boson.axes,EuclideanSpace.basisFun_apply]

def pointVal (r : Point) : Fin 2 → ℝ := ![r.1,r.2]

lemma dot_axis (r : Point) (i : Fin 2) : dotR r (q (Boson.axes i)) = pointVal r i := by
  fin_cases i
  · exact (zeroAxis r).1
  · exact (zeroAxis r).2

lemma linear_axis (w : ℝ) (r s : Point) (i : Fin 2) :
    linearTerm w r s (axis (.inl i)) =
      (pointVal (r+s) i / (squeeze w:ℂ))*Complex.I ∧
    linearTerm w r s (axis (.inr i)) =
      -(pointVal (r-s) i:ℂ) / (squeeze w * (w:ℂ)) := by
  have hz (x : Point) : dotR x 0 = 0 := by simp [dotR]
  simp [linearTerm,axis,(q_axis i).1,(i_axis i).1,(i_axis i).2,dot_axis,hz]

lemma quadratic_axis (w : ℝ) (i : Fin 2) :
    quadraticTerm w (axis (.inl i)) = w ∧ quadraticTerm w (axis (.inr i)) = 1/(w:ℂ) := by
  simp [quadraticTerm,axis,(q_axis i).1,(q_axis i).2,(i_axis i).1,(i_axis i).2]

end GaussianActivation.Boson.Lab

namespace GaussianActivation.Boson.Lab
open Fixed Receiver Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder

lemma squeeze_inverse {w : ℝ} (hw : 0 < w) :
    (w + mass) / nu (ratio w) = 1/(squeeze w)^2 := by
  rw [squeeze_sq hw,one_div,inv_div]

set_option maxHeartbeats 650000 in
lemma photon_sum {w : ℝ} (hw : 0 < w) (r s : Point) :
    ∑ i : Fin 2 ⊕ Fin 2, (inputOverlap w r s:ℂ) *
      (quadraticTerm w (axis i) - (linearTerm w r s (axis i))^2 - 1) / 4 =
        (photonEntry w r s:ℂ) := by
  rw [Fintype.sum_sum_type,photonEntry,squeeze_inverse hw]
  simp only [(fun i => (linear_axis w r s i).1),(fun i => (linear_axis w r s i).2),
    (fun i => (quadratic_axis w i).1),(fun i => (quadratic_axis w i).2),
    mul_pow,Complex.I_sq,Fin.sum_univ_two,pointVal,Matrix.cons_val_zero, Matrix.cons_val_one,sq]
  push_cast
  ring

theorem letter_energy {w : ℝ} (hw : 0 < w) (r s : Point) :
    HasEnergy Port (letter w r s) (photonEntry w r s) := by
  rw [← photon_sum hw]
  exact energy_gaussian (X := Port) (f := letter w r s)
    (l := fun i => linearTerm w r s (axis i)) (q := fun i => quadraticTerm w (axis i))
    (letter_zero hw _ _) (fun i => by
      change Fin 2 ⊕ Fin 2 at i
      cases i <;> exact letter_line hw _ _ _)

end GaussianActivation.Boson.Lab
end
