module

public import GaussianActivationFull.Projection

@[expose] public section
noncomputable section

namespace GaussianActivation.Williamson
open Short Module Boson Oscillator
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

abbrev PairSpace (A B : Type) := WithLp 2 (A × B)

def pair (a : A) (b : B) : PairSpace A B := WithLp.toLp 2 (a,b)

def left (A B : Type) [NormedAddCommGroup A] [NormedAddCommGroup B]
    [InnerProductSpace ℂ A] [InnerProductSpace ℂ B] : PairSpace A B →ₗ[ℝ] A :=
  (LinearMap.fst ℝ A B).comp (WithLp.linearEquiv 2 ℝ _).toLinearMap

def right (A B : Type) [NormedAddCommGroup A] [NormedAddCommGroup B]
    [InnerProductSpace ℂ A] [InnerProductSpace ℂ B] : PairSpace A B →ₗ[ℝ] B :=
  (LinearMap.snd ℝ A B).comp (WithLp.linearEquiv 2 ℝ _).toLinearMap

def pairMap {V : Type} [AddCommGroup V] [Module ℝ V] (M : V →ₗ[ℝ] A) (Z : V →ₗ[ℝ] B) :
    V →ₗ[ℝ] PairSpace A B :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp (M.prod Z)

lemma pairMap_val {V : Type} [AddCommGroup V] [Module ℝ V] (M : V →ₗ[ℝ] A)
    (Z : V →ₗ[ℝ] B) (x : V) : pairMap M Z x = pair (M x) (Z x) := rfl

lemma omega_pair (x y : PairSpace A B) :
    omega _ x y = omega A x.ofLp.1 y.ofLp.1 + omega B x.ofLp.2 y.ofLp.2 := by
  rw [omega_eq,WithLp.prod_inner_apply,Complex.add_im,omega_eq,omega_eq]

lemma omega_parts (x z : A) (y w : B) :
    omega _ (pair x y) (pair z w) = omega A x z + omega B y w := omega_pair _ _


end GaussianActivation.Williamson

namespace GaussianActivation.Williamson
open Short Module Boson Oscillator
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

theorem complete_rows (L : B →ₗ[ℝ] A) (h : ∀ x y, omega A (L x) (L y) = omega B x y) :
    ∃ (n : ℕ) (R : PairSpace (Quad n) B ≃ₗ[ℝ] A),
      (∀ x y, omega A (R x) (R y) = omega _ x y) ∧ ∀ b, R (pair 0 b) = L b := by
  let K := orthKer (omega_canonical B) (omega A) L
  have hc := orth_canonical (omega_canonical B) (omega_canonical A) h
  obtain ⟨n,D,_⟩ := reduction_aux _ ((metric_definite A).restrict K) hc le_rfl
  let G := split _ L (proj_right (omega_canonical B) h)
  let R := (((WithLp.linearEquiv 2 ℝ (Quad n × B)).trans (LinearEquiv.prodComm ℝ _ _)).trans
    ((LinearEquiv.refl ℝ B).prodCongr D.quad.symm)).trans G.symm
  have e (x : PairSpace (Quad n) B) :
      R x = L x.ofLp.2 + (D.quad.symm x.ofLp.1).val := rfl
  refine ⟨n,R,fun x y => ?_,fun b => ?_⟩
  · rw [e,e,omega_pair,map_add (omega A),LinearMap.add_apply,map_add,map_add,
      h,orth_right,(omega_canonical A).alt (L x.ofLp.2),orth_right]
    have ht := D.canonical (D.quad.symm x.ofLp.1) (D.quad.symm y.ofLp.1)
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at ht
    rw [ht,neg_zero,add_zero,zero_add,add_comm]
    rfl
  · change L b + (D.quad.symm 0).val = _
    rw [map_zero,Submodule.coe_zero,add_zero]


end GaussianActivation.Williamson

namespace GaussianActivation.Williamson
open Short Module Boson Oscillator
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The environment precedes the receiver at the output. -/
structure Dilation (N : Gaussian A B) (E F : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] where
  R : PairSpace F B ≃ₗ[ℝ] PairSpace A E
  Z : B →ₗ[ℝ] E
  symp : ∀ x y, omega _ (R x) (R y) = omega _ x y
  gain : ∀ x, R (pair 0 x) = pair (N.M x) (Z x)
  real : ∀ x y, metric E (Z x) (Z y) = N.Y.reLin x y

lemma gram_parts (N : Gaussian A B) (Z : B →ₗ[ℝ] E) (hZ : ∀ x y, ⟪Z x,Z y⟫_ℂ = N.G x y) :
    (∀ x y, metric E (Z x) (Z y) = N.Y.reLin x y) ∧
      (∀ x y, omega _ (pairMap N.M Z x) (pairMap N.M Z y) = omega B x y) := by
  constructor
  · intro x y
    rw [metric_eq,hZ,Gaussian.G,Form.minus_apply,Complex.sub_re,N.C_re,add_sub_cancel_right]
    rfl
  intro x y
  rw [pairMap_val,pairMap_val,omega_parts,omega_eq,omega_eq,omega_eq,hZ,Gaussian.G,
    Form.minus_apply,Complex.sub_im,N.C_im,N.V_apply,add_sub_cancel]

theorem dilation [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] {N : Gaussian A B}
    (h : N.CP) :
    ∃ n, Nonempty (Dilation N (Quad (finrank ℝ B)) (Quad n)) := by
  obtain ⟨Z,hZ⟩ := OneWay.finite_gram _ h
  obtain ⟨hy,hs⟩ := gram_parts N Z hZ
  obtain ⟨n,R,hR,he⟩ := complete_rows _ hs
  exact ⟨n,⟨R,Z,hR,he,hy⟩⟩


end GaussianActivation.Williamson

namespace GaussianActivation.Williamson
open Short Module Boson Oscillator
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B} (P : Dilation N E F)

def Dilation.env := P.R.toLinearMap.comp (pairMap (.id : F →ₗ[ℝ] F) (0 : F →ₗ[ℝ] B))

def Dilation.input := (left A E).comp P.env

def Dilation.extra := (right A E).comp P.env

lemma Dilation.test (x : F) : P.R (pair x 0) = pair (P.input x) (P.extra x) := rfl

lemma Dilation.canonical (x y : F) :
    omega A (P.input x) (P.input y) + omega E (P.extra x) (P.extra y) = omega F x y := by
  rw [← omega_parts,← P.test,← P.test,P.symp,omega_parts]
  simp

lemma Dilation.imag (x y : B) :
    omega E (P.Z x) (P.Z y) = omega B x y - omega A (N.M x) (N.M y) := by
  have hh := P.symp (pair 0 x) (pair 0 y)
  rw [P.gain,P.gain,omega_parts,omega_parts,map_zero,zero_add] at hh
  exact eq_sub_of_add_eq' hh

lemma Dilation.onto (x : A) (p : E)
    (h : ∀ z, omega A (N.M z) x + omega E (P.Z z) p = 0) :
    ∃ u, P.input u = x ∧ P.extra u = p := by
  obtain ⟨u,hu⟩ := P.R.surjective (pair x p)
  have hz : u.ofLp.2 = 0 := by
    apply (omega_canonical B).sep
    intro z
    have hh := P.symp (pair 0 z) u
    rw [P.gain,hu,omega_parts,h,omega_pair] at hh
    change 0 = omega F 0 _ + omega B z u.ofLp.2 at hh
    rw [map_zero,LinearMap.zero_apply,zero_add] at hh
    rw [(omega_canonical B).alt,← hh,neg_zero]
  have he : pair u.ofLp.1 (0:B) = u := by rw [← hz]; rfl
  rw [← he,P.test] at hu
  exact ⟨_,congrArg (left A E) hu,congrArg (right A E) hu⟩


end GaussianActivation.Williamson

namespace GaussianActivation.Williamson
open Short Module Boson Oscillator
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B} (P : Dilation N E F) {W : Cross A}

def output (M : B →ₗ[ℝ] A) (Z : B →ₗ[ℝ] E) (W : Cross A) : Cross B :=
  W.compl₁₂ M M + (metric E).compl₁₂ Z Z

lemma output_apply (M : B →ₗ[ℝ] A) (Z : B →ₗ[ℝ] E) (x y : B) :
    output M Z W x y = W (M x) (M y) + metric E (Z x) (Z y) := rfl

lemma output_cover {M : B →ₗ[ℝ] A} {Z : B →ₗ[ℝ] E}
    (h : ∀ x y, omega A (M x) (M y) + omega E (Z x) (Z y) = omega B x y)
    (hw : Covers W (omega A)) : Covers (output M Z W) (omega B) := by
  refine ⟨fun x y => congrArg₂ (· + ·) (hw.1 _ _) ((metric_definite E).sym _ _),fun x y => ?_⟩
  rw [output_apply,output_apply,← h]
  linarith [hw.2 (M x) (M y),(vacuum_cover E).2 (Z x) (Z y)]

def Dilation.receiver := output N.M P.Z
def Dilation.environment := output P.input P.extra

lemma Dilation.rc (hw : Covers W (omega A)) : Covers (P.receiver W) (omega B) :=
  output_cover (fun x y => by rw [P.imag]; abel) hw

lemma Dilation.ec (hw : Covers W (omega A)) : Covers (P.environment W) (omega F) :=
  output_cover P.canonical hw

lemma output_add (M : B →ₗ[ℝ] A) (Z : B →ₗ[ℝ] E) (W : Cross A) (r : A →ₗ[ℝ] ℝ) :
    output M Z (addDirection W r) = addDirection (output M Z W) (r.comp M) := by
  ext x y
  rw [output_apply,addDirection_val,addDirection_val,output_apply,
    LinearMap.comp_apply,LinearMap.comp_apply]
  ring


end GaussianActivation.Williamson

end
