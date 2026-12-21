module

public import GaussianActivationFull.Reduction

@[expose] public section
noncomputable section

namespace GaussianActivation.Williamson
open Short Module
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {W J : Cross V}

attribute [local instance] InnerProductSpace.complexToReal

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]

def metric (A : Type) [NormedAddCommGroup A] [InnerProductSpace ℂ A] :=
  (Form.vacuum A).reLin

def omega (A : Type) [NormedAddCommGroup A] [InnerProductSpace ℂ A] :=
  (Form.vacuum A).imLin

lemma metric_eq (x y : A) : metric A x y = (⟪x,y⟫_ℂ).re := rfl

lemma omega_eq (x y : A) : omega A x y = (⟪x,y⟫_ℂ).im := rfl

lemma metric_self (x : A) : metric A x x = ‖x‖^2 := by
  rw [metric_eq,ip_square,Complex.ofReal_re]

theorem metric_definite (A : Type) [NormedAddCommGroup A] [InnerProductSpace ℂ A] :
    Definite (metric A) := by
  refine ⟨fun x y => (Form.vacuum A).re_comm x y,fun x hx => ?_⟩
  rw [metric_self]
  exact pow_pos (norm_pos_iff.mpr hx) _

theorem omega_canonical (A : Type) [NormedAddCommGroup A] [InnerProductSpace ℂ A] :
    Canonical (omega A) := by
  refine ⟨fun x y => (Form.vacuum A).im_swap y x,fun x hx => ?_⟩
  have hh := hx (Complex.I • x)
  rw [omega_eq,inner_smul_right,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_add,ip_square,Complex.ofReal_re] at hh
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hh)

lemma vacuum_cover (A : Type) [NormedAddCommGroup A] [InnerProductSpace ℂ A] :
    Covers (metric A) (omega A) :=
  ⟨(metric_definite A).sym,Form.vacuum_positive A⟩

end GaussianActivation.Williamson

namespace GaussianActivation.Williamson
open Short Module
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {W J : Cross V}

attribute [local instance] InnerProductSpace.complexToReal

abbrev Quad (n : ℕ) := EuclideanSpace ℂ (Fin n)

variable {n : ℕ}

def unpack (n : ℕ) : Quad n ≃ₗ[ℝ] (Fin n → ℂ) := WithLp.linearEquiv 2 ℝ _

lemma omega_quad (a b : Quad n) :
    omega (Quad n) a b = ∑ i, (⟪a i,b i⟫_ℂ).im := by
  rw [omega_eq,PiLp.inner_apply,Complex.im_sum]

lemma metric_quad (a b : Quad n) :
    metric (Quad n) a b = ∑ i, (⟪a i,b i⟫_ℂ).re := by
  rw [metric_eq,PiLp.inner_apply,Complex.re_sum]

lemma dimension (D : Reduction W J n) : finrank ℝ V = 2*n := by
  rw [D.coord.finrank_eq,finrank_pi_fintype]
  simp [mul_comm]

def Reduction.quad (D : Reduction W J n) := D.coord.trans (unpack n).symm

lemma Reduction.canonical (D : Reduction W J n) (x y : V) :
    omega (Quad n) (D.quad x) (D.quad y) = J x y := by
  rw [omega_quad,D.skew]
  rfl

def Reduction.floor (D : Reduction W J n) : Cross V :=
  (metric (Quad n)).compl₁₂ D.quad.toLinearMap D.quad.toLinearMap

lemma Reduction.floor_le (D : Reduction W J n) (h : ∀ i, 1 ≤ D.ν i) (x : V) :
    D.floor x x ≤ W x x := by
  change metric (Quad n) (D.quad x) (D.quad x) ≤ _
  rw [metric_quad,D.real]
  refine Finset.sum_le_sum fun i _ => ?_
  have hn : 0 ≤ (⟪D.coord x i,D.coord x i⟫_ℂ).re := by rw [ip_square,Complex.ofReal_re]; positivity
  exact le_mul_of_one_le_left hn (h i)

lemma Reduction.floor_cover (D : Reduction W J n) : Covers D.floor J := by
  refine ⟨fun x y => (metric_definite _).sym _ _,fun x y => ?_⟩
  rw [← D.canonical]
  exact (vacuum_cover _).2 _ _

end GaussianActivation.Williamson

end
