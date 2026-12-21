module

public import GaussianActivationFull.GaussianEnergy

@[expose] public section
noncomputable section

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson Oscillator
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {M : Gaussian A A} {Z U V : A →ₗ[ℝ] A}

/-- Two output ports of a vacuum dilation. All gains act on tests. -/
structure Ports (M : Gaussian A A) (Z U V : A →ₗ[ℝ] A) : Prop where
  noise : ∀ x y, metric A (Z x) (Z y) = M.Y.reLin x y
  receiver : ∀ x y, omega A (M.M x) (M.M y) + omega A (Z x) (Z y) = omega A x y
  env : ∀ x y, omega A (U x) (U y) + omega A (V x) (V y) = omega A x y
  cross : ∀ x y, omega A (M.M x) (U y) + omega A (Z x) (V y) = 0

def rows (M : Gaussian A A) (Z U V : A →ₗ[ℝ] A) :=
  pairMap ((M.M.comp (right A A))+(U.comp (left A A)))
    ((Z.comp (right A A))+(V.comp (left A A)))

lemma rows_val (x : PairSpace A A) :
    rows M Z U V x = pair (M.M x.ofLp.2 + U x.ofLp.1) (Z x.ofLp.2 + V x.ofLp.1) := rfl

lemma Ports.symp (h : Ports M Z U V) (x y : PairSpace A A) :
    omega _ (rows M Z U V x) (rows M Z U V y) = omega _ x y := by
  rw [rows_val,rows_val,omega_parts,omega_pair]
  simp only [map_add,LinearMap.add_apply]
  rw [(omega_canonical A).alt (U _) (M.M _),(omega_canonical A).alt (V _) (Z _)]
  linarith only [h.receiver x.ofLp.2 y.ofLp.2,h.env x.ofLp.1 y.ofLp.1,
    h.cross x.ofLp.2 y.ofLp.1,h.cross y.ofLp.2 x.ofLp.1]

lemma Ports.bijective [FiniteDimensional ℝ A] (h : Ports M Z U V) :
    Function.Bijective (rows M Z U V) := by
  have hi : Function.Injective (rows M Z U V) := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx => ?_)
    apply (omega_canonical _).sep
    intro y
    rw [← h.symp,hx,map_zero,LinearMap.zero_apply]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

def Ports.dil [FiniteDimensional ℝ A] (h : Ports M Z U V) : Dilation M A A where
  R := LinearEquiv.ofBijective _ h.bijective
  Z := Z
  symp := h.symp
  real := h.noise
  gain x := by
    change pair (M.M x + U 0) (Z x + V 0) = _
    rw [map_zero,map_zero,add_zero,add_zero]

lemma Ports.ports [FiniteDimensional ℝ A] (h : Ports M Z U V) :
    h.dil.input = U ∧ h.dil.extra = V := by
  constructor
  · ext x
    change M.M 0 + U x = U x
    rw [map_zero,zero_add]
  ext x
  change Z 0 + V x = V x
  rw [map_zero,zero_add]

end GaussianActivation.Loss

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson Oscillator
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {M : Gaussian A A} {K : Gaussian B B} {Z U V : A →ₗ[ℝ] A} {R G H : B →ₗ[ℝ] B}

def joinMap (L : A →ₗ[ℝ] A) (J : B →ₗ[ℝ] B) :=
  pairMap (L.comp (left A B)) (J.comp (right A B))

lemma join_val (L : A →ₗ[ℝ] A) (J : B →ₗ[ℝ] B) (x : PairSpace A B) :
    joinMap L J x = pair (L x.ofLp.1) (J x.ofLp.2) := rfl

lemma metric_parts (x z : A) (y w : B) :
    metric _ (pair x y) (pair z w) = metric A x z + metric B y w := by
  rw [metric_eq,WithLp.prod_inner_apply,Complex.add_re]
  rfl

lemma Ports.boxed (h : Ports M Z U V) (g : Ports K R G H) :
    Ports (box M K) (joinMap Z R) (joinMap U G) (joinMap V H) := by
  constructor
  · intro x y
    rw [join_val,join_val,metric_parts,h.noise,g.noise,box_noise]
  · intro x y
    simp only [box_gain,join_val,omega_parts]
    rw [omega_pair x y]
    linarith only [h.receiver x.ofLp.1 y.ofLp.1,g.receiver x.ofLp.2 y.ofLp.2]
  · intro x y
    simp only [join_val,omega_parts]
    rw [omega_pair x y]
    linarith only [h.env x.ofLp.1 y.ofLp.1,g.env x.ofLp.2 y.ofLp.2]
  intro x y
  simp only [box_gain,join_val,omega_parts]
  linarith only [h.cross x.ofLp.1 y.ofLp.1,g.cross x.ofLp.2 y.ofLp.2]

end GaussianActivation.Loss

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson Oscillator
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

def attenuation (x : ℝ) : ℂ →ₗ[ℝ] ℂ := Real.sqrt x • LinearMap.id

def loss (η : ℝ) := phase η (1-η)

lemma attenuation_val (x : ℝ) (z : ℂ) : attenuation x z = Real.sqrt x • z := rfl

lemma scaled (x : ℝ) (h : 0 ≤ x) (z w : ℂ) :
    omega ℂ (attenuation x z) (attenuation x w) = x * omega ℂ z w := by
  simp only [attenuation_val,map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_assoc,← pow_two,
    Real.sq_sqrt h]

lemma beam (h : 0 < η) (h' : η < 1) :
    Ports (loss η) (attenuation (1-η)) (attenuation (1-η)) (-attenuation η) := by
  have he : 0 ≤ 1-η := sub_nonneg.mpr h'.le
  constructor
  · intro x y
    simp only [attenuation_val,map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_assoc,← pow_two,
      Real.sq_sqrt he]
    exact (Phase.noise η (1-η) x y).symm
  · intro x y
    change omega ℂ (attenuation η x) (attenuation η y) + _ = _
    rw [scaled _ h.le,scaled _ he]
    ring
  · intro x y
    simp only [LinearMap.neg_apply,map_neg,neg_neg,scaled _ he,scaled _ h.le]
    ring
  intro x y
  change omega ℂ (attenuation η x) _ + _ = _
  simp only [LinearMap.neg_apply,attenuation_val,map_smul,map_neg,LinearMap.smul_apply,smul_eq_mul]
  ring

lemma helper_ports (hk : 0 < κ) :
    Ports (Strength.H κ) (Strength.reservoir κ κ) (Strength.reservoir κ κ)
      (Strength.environment κ) :=
  ⟨fun _ _ => (Complex.ofReal_re _).symm,Strength.receiver_ccr hk,Strength.environment_ccr hk,
    Strength.cross_ccr κ⟩

abbrev Three := PairSpace Fixed.Modes ℂ

def device (κ η : ℝ) := box (Strength.H κ) (loss η)
def received (κ η : ℝ) := joinMap (Strength.gain κ) (attenuation η)
def middle (κ η : ℝ) := joinMap (Strength.reservoir κ κ) (attenuation (1-η))
def reflected (κ η : ℝ) := joinMap (Strength.environment κ) (-attenuation η)

theorem combined (hk : 0 < κ) (h : 0 < η) (h' : η < 1) :
    Ports (device κ η) (middle κ η) (middle κ η) (reflected κ η) :=
  (helper_ports hk).boxed (beam h h')

end GaussianActivation.Loss

end
