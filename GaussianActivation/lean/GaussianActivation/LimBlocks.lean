module

public import GaussianActivation.Minimum

@[expose] public section
noncomputable section

namespace GaussianActivation.Lim
open Matrix
open Real (sqrt)

abbrev M₂ := Matrix (Fin 2) (Fin 2) ℝ
def a := sqrt 2 + sqrt 3
def b := (1+sqrt 3)/sqrt 2

lemma parameters : 1 ≤ a ∧ 1 ≤ b := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have k := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hr := Real.sqrt_nonneg 2
  have hu := Real.sqrt_nonneg 3
  constructor
  · unfold a; nlinarith
  unfold b
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma substituted :
    (a-a⁻¹ = 2*sqrt 2) ∧ (a+a⁻¹ = 2*sqrt 3) ∧
    (b-b⁻¹ = sqrt 2) ∧ (b+b⁻¹ = sqrt 6) := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have k := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have ha : a⁻¹ = sqrt 3-sqrt 2 := by
    apply inv_eq_of_mul_eq_one_right
    unfold a
    nlinarith
  have hb : b⁻¹ = (sqrt 3-1)/sqrt 2 := by
    apply inv_eq_of_mul_eq_one_right
    unfold b
    field_simp
    nlinarith
  rw [ha,hb]
  unfold a b
  refine ⟨by ring,by ring,?_,?_⟩
  · field_simp
    linarith
  rw [show (6:ℝ) = 2*3 by norm_num,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  rw [h]
  ring

/-- Receiver blocks from Lim--Takagi--Adesso--Lee (A.6), with the
position and momentum rows separated. The last two modes are vacuum. -/
def xBlock (u v δ : ℝ) : M₂ :=
  !![δ*((u^2-1)/(2*u)),(u^2+1)/(2*sqrt 3*u);
     -((u^2+1)/(2*sqrt 3*u)),δ*((-u+2*v-2/v+1/u)/6)]

def zBlock (u v δ : ℝ) : M₂ :=
  !![(u^2+1)/(sqrt 6*u),0;
     -(δ*((u+v)*(u*v-1)/(3*sqrt 2*u*v))),-((v^2+1)/(sqrt 6*v))]

lemma blocks (δ : ℝ) :
    xBlock a b δ = !![δ*sqrt 2,1;-1,0] ∧
    zBlock a b δ = !![sqrt 2,0;-δ,-1] := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := substituted
  have ha := lt_of_lt_of_le zero_lt_one parameters.1
  have hb := lt_of_lt_of_le zero_lt_one parameters.2
  have hs : sqrt 6 = sqrt 2*sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have v₁ : (a^2-1)/(2*a) = sqrt 2 := by
    rw [show (a^2-1)/(2*a) = (a-a⁻¹)/2 by field_simp,h₁]
    ring
  have v₂ : (a^2+1)/(2*sqrt 3*a) = 1 := by
    rw [show (a^2+1)/(2*sqrt 3*a) = (a+a⁻¹)/(2*sqrt 3) by field_simp,h₂]
    exact div_self (by positivity)
  have v₃ : (-a+2*b-2/b+1/a)/6 = 0 := by
    rw [div_eq_mul_inv (2:ℝ) b,one_div]
    linarith only [h₁,h₃]
  have v₄ : (a^2+1)/(sqrt 6*a) = sqrt 2 := by
    rw [show (a^2+1)/(sqrt 6*a) = (a+a⁻¹)/sqrt 6 by field_simp,h₂,hs]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have v₅ : (b^2+1)/(sqrt 6*b) = 1 := by
    rw [show (b^2+1)/(sqrt 6*b) = (b+b⁻¹)/sqrt 6 by field_simp,h₄]
    exact div_self (by positivity)
  have v₆ : (a+b)*(a*b-1)/(3*sqrt 2*a*b) = 1 := by
    rw [show (a+b)*(a*b-1)/(3*sqrt 2*a*b) = ((a-a⁻¹)+(b-b⁻¹))/(3*sqrt 2)
      by field_simp; ring,h₁,h₃]
    field_simp
    ring
  simp only [xBlock,zBlock,v₁,v₂,v₃,v₄,v₅,v₆,mul_zero,mul_one,and_self]

def x₁ : M₂ := !![sqrt 2,1;-1,0]
def x₂ : M₂ := !![-sqrt 2,1;-1,0]
def rot : M₂ := !![0,1;-1,0]
def y₁ : M₂ := !![2,-sqrt 2;-sqrt 2,2]
def y₂ : M₂ := !![2,sqrt 2;sqrt 2,2]

lemma gains : xBlock a b 1 = x₁ ∧ xBlock a b (-1) = x₂ := by
  simp [(blocks _).1,x₁,x₂]

lemma noise : zBlock a b 1 * (zBlock a b 1)ᵀ = y₁ ∧
    zBlock a b (-1) * (zBlock a b (-1))ᵀ = y₂ := by
  rw [(blocks _).2,(blocks _).2]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [y₁,y₂,Matrix.mul_apply,Fin.sum_univ_two,← pow_two]

end GaussianActivation.Lim
end
