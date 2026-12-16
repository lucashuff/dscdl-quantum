module

public import GaussianActivation.LimBlocks

@[expose] public section
noncomputable section

namespace GaussianActivation.Lim
open Matrix
open Real (sqrt)

def interleave (A B : M₂) : Zoo.M₄ :=
  !![A 0 0,0,A 0 1,0;0,B 0 0,0,B 0 1;A 1 0,0,A 1 1,0;0,B 1 0,0,B 1 1]

lemma il_mul (A B C D : M₂) :
    interleave A B * interleave C D = interleave (A*C) (B*D) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [interleave,Matrix.mul_apply,Fin.sum_univ_four,Fin.sum_univ_two]

lemma il_trans (A B : M₂) : (interleave A B)ᵀ = interleave Aᵀ Bᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [interleave]

lemma canonical {A B : M₂} (h : A*Bᵀ = 1) :
    interleave A B * Zoo.Ω * (interleave A B)ᵀ = Zoo.Ω := by
  have hh : B*Aᵀ = 1 := by simpa using congrArg Matrix.transpose h
  have he : interleave A B * Zoo.Ω = Zoo.Ω * interleave B A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [interleave,Zoo.Ω,Matrix.mul_apply,Fin.sum_univ_four]
  have h1 : interleave 1 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [interleave]
  rw [he,il_trans,mul_assoc,il_mul,hh,h,h1,Matrix.mul_one]

def r := sqrt (sqrt 2)
lemma r_pos : 0 < r := by unfold r; positivity
lemma r_sq : r^2 = sqrt 2 := Real.sq_sqrt (by positivity)
lemma r_four : r^4 = 2 := by
  rw [show 4 = 2*2 by rfl,pow_mul,r_sq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
def G : M₂ := !![r⁻¹,0;r⁻¹,r]
def Gp : M₂ := !![r,-r⁻¹;0,r⁻¹]
def U : M₂ := !![r⁻¹,-r⁻¹;0,r]
def Up : M₂ := !![r,0;r⁻¹,r⁻¹]

lemma canonical_blocks : G * Gpᵀ = 1 ∧ U * Upᵀ = 1 := by
  have hn := r_pos
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [G,Gp,U,Up,Matrix.one_apply,Matrix.mul_apply,Fin.sum_univ_two,hn.ne']

lemma signal : G*x₁*U = 1 ∧ Gp*x₂*Up = rot := by
  have hn := r_pos
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [G,Gp,U,Up,x₁,x₂,rot,Matrix.one_apply,Matrix.mul_apply,Fin.sum_univ_two,
      ← r_sq,hn.ne'] <;> field_simp <;> linarith only [r_four]

lemma thermal : G*y₁*Gᵀ = sqrt 2 • (1 : M₂) ∧ Gp*y₂*Gpᵀ = sqrt 2 • (1 : M₂) := by
  have hn := r_pos
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [G,Gp,y₁,y₂,Matrix.one_apply,Matrix.mul_apply,Fin.sum_univ_two,
      ← r_sq,hn.ne'] <;> field_simp <;> linarith only [r_four]

def X := interleave (xBlock a b 1) (xBlock a b (-1))
def Z := interleave (zBlock a b 1) (zBlock a b (-1))
def Y := Z * Zᵀ
def input := interleave U Up
def output := interleave G Gp

/-- Local Gaussian changes to the exact canonical κ=1 helper. This
symplectic equivalence is distinct from the SSY passive phase. -/
theorem identification :
    1 ≤ a ∧ 1 ≤ b ∧ input * Zoo.Ω * inputᵀ = Zoo.Ω ∧
    output * Zoo.Ω * outputᵀ = Zoo.Ω ∧ output * X * input = SSY.H1 ∧
    output * Y * outputᵀ = SSY.Y := by
  refine ⟨parameters.1,parameters.2,canonical canonical_blocks.2,
    canonical canonical_blocks.1,?_,?_⟩
  · rw [output,X,input,gains.1,gains.2,il_mul,il_mul,signal.1,signal.2]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [interleave,rot,SSY.H1,Matrix.one_apply]
  rw [output,Y,Z,il_trans,il_mul,noise.1,noise.2,il_mul,il_trans,il_mul,thermal.1,thermal.2]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [interleave,SSY.Y,Matrix.one_apply]

end GaussianActivation.Lim
end
