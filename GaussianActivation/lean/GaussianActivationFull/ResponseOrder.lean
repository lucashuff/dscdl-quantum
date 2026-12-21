module

public import GaussianActivationFull.Products

@[expose] public section
noncomputable section

namespace GaussianActivation.GaussianInputs
open Williamson Short Module Boson Oscillator
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable (P : Dilation N E F) {W : Cross A} {t : ℝ}

def p (t : ℝ) (a b : E) := -(Complex.I • a) - (t:ℂ) • b
def q (t : ℝ) (a b : E) := -(Complex.I • b) + (t:ℂ) • a

lemma p_val (a b u : E) : omega E u (p t a b) = -metric E u a - t*omega E u b := by
  rw [omega_eq,metric_eq,omega_eq,p,inner_sub_right,inner_neg_right,inner_smul_right,inner_smul_right]
  simp

lemma q_val (a b u : E) : omega E u (q t a b) = -metric E u b + t*omega E u a := by
  rw [omega_eq,metric_eq,omega_eq,q,inner_add_right,inner_neg_right,inner_smul_right,inner_smul_right]
  simp

lemma vacuum_cost (a b : E) :
    cost (metric E) (omega E) t (p t a b) (q t a b) =
      (1-t^2) * cost (metric E) (omega E) (-t) a b := by
  simp only [cost,metric_eq,omega_eq,p,q,inner_sub_left,inner_sub_right,inner_add_left,
    inner_add_right,inner_neg_left,inner_neg_right,inner_smul_left,inner_smul_right,
    Complex.conj_I,Complex.conj_ofReal,← inner_conj_symm (𝕜 := ℂ) a b,Complex.mul_im,
    Complex.mul_re,Complex.add_re,Complex.sub_re,Complex.add_im,Complex.sub_im,
    Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im,ip_square]
  ring

lemma in_interval (ht : t ∈ interval) : |t| < 1 :=
  (abs_of_pos ht.1).trans_lt ht.2

lemma Dilation_imag (x y : B) : omega E (P.Z x) (P.Z y) = defect N x y := P.imag x y

lemma vacuum_trial {x z w : B} (s : Solve N.Y.reLin (defect N) (-t) ((pull N).flip x) z w) :
    ∃ u v, P.input u = N.M x ∧ P.input v = 0 ∧
      cost (metric E) (omega E) t (P.extra u) (P.extra v) = (1-t^2)*pull N z x := by
  obtain ⟨u,hu,he⟩ := P.onto (N.M x) (p t (P.Z z) (P.Z w)) (fun i => by
    rw [p_val,P.real,Dilation_imag]
    change pull N i x + _ = _
    have hr : N.Y.reLin i z - -t*defect N i w = pull N i x := s.re i
    linarith)
  obtain ⟨v,hv,hf⟩ := P.onto 0 (q t (P.Z z) (P.Z w)) (fun i => by
    rw [map_zero,q_val,P.real,Dilation_imag]
    linarith [s.im i])
  refine ⟨u,v,hu,hv,?_⟩
  rw [he,hf,vacuum_cost,cost,P.real,P.real,Dilation_imag]
  rw [s.self (defect_alt N)]
  rfl

end GaussianActivation.GaussianInputs

namespace GaussianActivation.GaussianInputs
open Williamson Short Module Boson Oscillator
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable (P : Dilation N E F) {W : Cross A} {t : ℝ}

lemma cost_smul (Y J : Cross B) (t a : ℝ) (x y : B) :
    cost Y J t (a • x) (a • y) = a^2 * cost Y J t x y := by
  simp only [cost,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

lemma bound_trial (h : Good N) (ht : t ∈ interval) {x z w : B}
    (s : Solve N.Y.reLin (defect N) (-t) ((pull N).flip x) z w) (y : B) :
    (1-t^2)*pull N z x ≤ cost N.Y.reLin (omega B) t x y := by
  let a := Real.sqrt (1-t^2)
  have ha : a^2 = 1-t^2 := Real.sq_sqrt (by nlinarith [ht.1,ht.2])
  have hh := h.skew t ht a (Real.sqrt_nonneg _) ha x y (a • z) (a • w)
  have he : cost N.Y.reLin (defect N) (-t) z w = pull N z x := s.self (defect_alt N)
  rw [cost_smul,he,map_smul,LinearMap.smul_apply,smul_eq_mul,ha] at hh
  linarith only [hh,congrArg (· * pull N z x) ha]

lemma trial (h : Good N) (ht : t ∈ interval) (x y : B) (hw : Covers W (omega A))
    [FiniteDimensional ℝ B] :
    ∃ u v, P.input u = N.M x ∧
      cost (P.environment W) (omega F) t u v ≤ cost (P.receiver W) (omega B) t x y := by
  obtain ⟨z,w,s⟩ := solve (defect_alt N) h.definite (cp_cover h.cp)
    (show |-t| < 1 by rw [abs_neg]; exact in_interval ht) ((pull N).flip x)
  obtain ⟨u,v,hu,hv,hc⟩ := vacuum_trial P s
  refine ⟨u,v,hu,?_⟩
  have hh := hc.trans_le (bound_trial h ht s y)
  simp only [cost] at hh
  rw [cost,cost,Dilation.receiver,Dilation.environment,output_apply,output_apply,
    output_apply,output_apply,P.real,P.real,← P.canonical,hu,hv]
  simp only [map_zero,zero_add]
  linarith only [hh,cov_nonneg (omega_canonical A).alt hw (N.M y)]

end GaussianActivation.GaussianInputs

namespace GaussianActivation.GaussianInputs
open Williamson Short Module Boson Oscillator
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable (P : Dilation N E F) {W : Cross A} {t : ℝ}

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

variable {x y : B} {u v : F} {r : A →ₗ[ℝ] ℝ}

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma responses (h : Good N) (ht : t ∈ interval) (hw : Covers W (omega A))
    (s : Solve (P.receiver W) (omega B) t (r.comp N.M) x y)
    (l : Solve (P.environment W) (omega F) t (r.comp P.input) u v) :
    r (N.M x) ≤ r (P.input u) := by
  obtain ⟨a,b,ha,hb⟩ := trial P h ht x y hw
  have hi := l.maximal (omega_canonical F).alt (definite_of_covers (omega_canonical F) (P.ec hw))
    (P.ec hw) (in_interval ht) a b
  rw [LinearMap.comp_apply,LinearMap.comp_apply,ha] at hi
  have hh : cost (P.receiver W) (omega B) t x y = r (N.M x) := s.self (omega_canonical B).alt
  rw [hh] at hb
  unfold cost at hb
  linarith

lemma single_ratio {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℂ T]
    [FiniteDimensional ℝ T] {H G : Cross T} (hh : Covers H (omega T)) (hg : Covers G (omega T))
    {s : T →ₗ[ℝ] ℝ} {a b : T} (hs : Solve H (omega T) t s a b) (e : G = addDirection H s) :
    discriminant hg t = discriminant hh t * (1 + s a) := by
  subst G
  exact hs.ratio (omega_canonical T) hh.1 (spec hh) (spec hg)

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ E] in
lemma ratio_step (h : Good N) (ht : t ∈ interval) (hw : Covers W (omega A))
    (r : A →ₗ[ℝ] ℝ) :
    let h' := addDirection_cover hw r
    discriminant (P.rc h') t * discriminant (P.ec hw) t ≤
      discriminant (P.rc hw) t * discriminant (P.ec h') t := by
  intro hw'
  have hx := P.rc hw'
  have hy := P.ec hw'
  have hb : P.receiver (addDirection W r) = addDirection (P.receiver W) (r.comp N.M) :=
    output_add N.M P.Z W r
  have hc : P.environment (addDirection W r) = addDirection (P.environment W) (r.comp P.input) :=
    output_add P.input P.extra W r
  obtain ⟨x,y,s⟩ := solve (omega_canonical B).alt
    (definite_of_covers (omega_canonical B) (P.rc hw)) (P.rc hw) (in_interval ht) (r.comp N.M)
  obtain ⟨u,v,l⟩ := solve (omega_canonical F).alt
    (definite_of_covers (omega_canonical F) (P.ec hw)) (P.ec hw) (in_interval ht) (r.comp P.input)
  rw [single_ratio _ hx s hb,single_ratio _ hy l hc,mul_right_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (responses P h ht hw s l) _)
    (mul_pos (discriminant_pos _ ht) (discriminant_pos _ ht)).le

end GaussianActivation.GaussianInputs

end
