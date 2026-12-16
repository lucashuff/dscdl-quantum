module

public import GaussianActivation.ReflectRate

@[expose] public section
noncomputable section

namespace GaussianActivation.SSY
open Fixed Matrix
open scoped InnerProductSpace ComplexConjugate

/-- Eq. (1) of Smith, Smolin and Yard in the order q₁,p₁,q₂,p₂.
This gain is symmetric. On tests we use its transpose. -/
def X : Zoo.M₄ := !![-1,0,0,0; 0,0,0,1; 0,0,1,0; 0,1,0,0]
def Y : Zoo.M₄ := Real.sqrt 2 • (1 : Zoo.M₄)
def phaseMatrix : Zoo.M₄ := !![-1,0,0,0; 0,-1,0,0; 0,0,1,0; 0,0,0,1]
def H1 : Zoo.M₄ := !![1,0,0,0; 0,0,0,1; 0,0,1,0; 0,-1,0,0]

theorem matrix_equation : H1 * phaseMatrix = X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [H1,phaseMatrix,X,Matrix.mul_apply,Fin.sum_univ_four]

def gain : Modes →ₗ[ℝ] Modes where
  toFun x := join (-(q x).1,(q x).2) ((p x).2,(p x).1)
  map_add' x y := by apply eq_of_qp <;> simp [add_comm]
  map_smul' t x := by apply eq_of_qp <;> simp

def channel : Gaussian Modes Modes where
  M := gain
  Y := noiseForm Modes (Real.sqrt 2)
  realY x y := by
    change ((Real.sqrt 2 : ℂ) * ((⟪x,y⟫_ℂ).re : ℂ)).im = 0
    rw [← Complex.ofReal_mul,Complex.ofReal_im]
  d := 0

def phaseShift : Modes →ₗ[ℂ] Modes where
  toFun x := WithLp.toLp 2 ![-x 0,x 1]
  map_add' x y := by apply PiLp.ext; intro i; fin_cases i <;> simp [add_comm]
  map_smul' t x := by apply PiLp.ext; intro i; fin_cases i <;> simp

lemma shift₀ (x : Modes) : phaseShift x 0 = -x 0 := rfl
lemma shift₁ (x : Modes) : phaseShift x 1 = x 1 := rfl
lemma involutive (x : Modes) : phaseShift (phaseShift x) = x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [shift₀,shift₁]

lemma unitary (x y : Modes) : ⟪phaseShift x,phaseShift y⟫_ℂ = ⟪x,y⟫_ℂ := by
  simp [ip_eq,dotProduct,Fin.sum_univ_two,shift₀,shift₁]

lemma q_phase (x : Modes) : q (phaseShift x) = (-(q x).1,(q x).2) := rfl
lemma p_phase (x : Modes) : p (phaseShift x) = (-(p x).1,(p x).2) := rfl

lemma gain_coords (x : Modes) :
    q (channel.M x) = (-(q x).1,(q x).2) ∧ p (channel.M x) = ((p x).2,(p x).1) :=
  ⟨rfl,rfl⟩

theorem gain_phase (x : Modes) : channel.M x = phaseShift ((Strength.H 1).M x) := by
  apply eq_of_qp
  · rw [(gain_coords x).1,q_phase,(Strength.H_gain _ _).1]
    simp [Strength.gainScale]
  · rw [(gain_coords x).2,p_phase,(Strength.H_gain _ _).2]
    simp [Strength.gainScale,rot]

theorem noise (x y : Modes) : channel.Y x y = (Strength.H 1).Y x y := by
  rw [Strength.noise one_pos]
  change (Real.sqrt 2:ℂ)*((⟪x,y⟫_ℂ).re:ℂ) = _
  norm_num [Strength.mass]

theorem x_basis (i : Fin 4) : channel.M (Zoo.basis i) = ∑ j, X i j • Zoo.basis j := by
  have qn (x : Modes) : q (-x) = -q x := by simpa using q_smul (-1) x
  have pn (x : Modes) : p (-x) = -p x := by simpa using p_smul (-1) x
  rw [Fin.sum_univ_four]
  apply eq_of_qp
  · rw [(gain_coords _).1]
    fin_cases i <;> simp [X,Zoo.basis,qn]
  · rw [(gain_coords _).2]
    fin_cases i <;> simp [X,Zoo.basis,pn]

theorem y_basis (i j : Fin 4) : channel.Y (Zoo.basis i) (Zoo.basis j) = (Y i j:ℂ) := by
  change (Real.sqrt 2:ℂ)*((⟪Zoo.basis i,Zoo.basis j⟫_ℂ).re:ℂ) = _
  rw [Zoo.standard_re,Y,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul]

theorem h_basis (i : Fin 4) :
    (Strength.H 1).M (Zoo.basis i) = ∑ j, H1 i j • Zoo.basis j := by
  have qn (x : Modes) : q (-x) = -q x := by simpa using q_smul (-1) x
  have pn (x : Modes) : p (-x) = -p x := by simpa using p_smul (-1) x
  rw [Fin.sum_univ_four]
  apply eq_of_qp
  · rw [(Strength.H_gain _ _).1]
    fin_cases i <;> simp [H1,Zoo.basis,qn,Strength.gainScale]
  · rw [(Strength.H_gain _ _).2]
    fin_cases i <;> simp [H1,Zoo.basis,rot,pn,Strength.gainScale]

theorem cp : channel.CP := by
  rw [Gaussian.cp_iff]
  intro x y
  rw [gain_phase,gain_phase,unitary,noise,noise]
  exact (Gaussian.cp_iff _).mp (Strength.cp one_pos) x y

theorem ppt : channel.PPT := by
  rw [Gaussian.ppt_iff]
  intro x y
  rw [gain_phase,gain_phase,unitary,noise,noise]
  exact (Gaussian.ppt_iff _).mp (Strength.ppt one_pos) x y

end GaussianActivation.SSY
end
