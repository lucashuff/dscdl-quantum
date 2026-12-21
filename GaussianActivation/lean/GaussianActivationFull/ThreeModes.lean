module

public import GaussianActivationFull.Triad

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

variable {κ η : ℝ}

variable {l r s h d : ℝ}

def single (a : Vec) (r s : ℝ) : Cross Three :=
  r • (pos a).smulRight (pos a) + s • (mom a).smulRight (mom a)

lemma single_val (a : Vec) (r s : ℝ) (x y : Three) :
    single a r s x y = r*(dot a (Q x)*dot a (Q y)) + s*(dot a (P x)*dot a (P y)) := by
  change r * (pos a x * pos a y) + s*(mom a x * mom a y) = _
  rw [pos_val,pos_val,mom_val,mom_val]

lemma single_sym (a : Vec) (r s : ℝ) : Short.Symmetric (single a r s) := by
  intro x y
  rw [single_val,single_val]
  ring

def input (T : Triad) (r δ : ℝ) : Cross Three :=
  single T.u r⁻¹ r + single T.v r r⁻¹ + single T.w (r⁻¹+δ) r

lemma weighted (hr : 0 < r) (x y : ℝ) :
    2*x*y ≤ r⁻¹*x^2 + r*y^2 := by
  apply le_of_mul_le_mul_left _ hr
  rw [mul_add,← mul_assoc r r⁻¹,mul_inv_cancel₀ hr.ne']
  linarith only [sq_nonneg (x-r*y)]

lemma input_physical (T : Triad) (hr : 0 < r) {δ : ℝ} (hd : 0 ≤ δ) :
    Covers (input T r δ) (omega Three) := by
  constructor
  · intro x y
    simp only [input,LinearMap.add_apply]
    rw [single_sym T.u _ _ x y,single_sym T.v _ _ x y,single_sym T.w _ _ x y]
  intro x y
  rw [omega_three,dot_express T (Q x),dot_express T (P x)]
  simp only [input,LinearMap.add_apply,single_val]
  linarith only [weighted hr (dot T.u (Q x)) (dot T.u (P y)),
    weighted hr (dot T.u (Q y)) (-dot T.u (P x)),
    weighted hr (dot T.v (P y)) (dot T.v (Q x)),
    weighted hr (dot T.v (P x)) (-dot T.v (Q y)),
    weighted hr (dot T.w (Q x)) (dot T.w (P y)),
    weighted hr (dot T.w (Q y)) (-dot T.w (P x)),
    mul_nonneg hd (sq_nonneg (dot T.w (Q x))),mul_nonneg hd (sq_nonneg (dot T.w (Q y)))]

lemma position (T : Triad) (r δ : ℝ) (x y : Vec) :
    input T r δ (join x 0) (join y 0) = r*dot x y +
      (r⁻¹-r)*dot T.u x*dot T.u y + (r⁻¹+δ-r)*dot T.w x*dot T.w y := by
  have he (a : Vec) : dot a 0 = 0 := by simp [dot,dotR]
  rw [dot_express T x y]
  simp only [input,LinearMap.add_apply,single_val,Q_join,P_join,he]
  ring

lemma momentum (T : Triad) (r δ : ℝ) (x y : Vec) :
    input T r δ (join 0 x) (join 0 y) = r*dot x y + (r⁻¹-r)*dot T.v x*dot T.v y := by
  have he (a : Vec) : dot a 0 = 0 := by simp [dot,dotR]
  rw [dot_express T x y]
  simp only [input,LinearMap.add_apply,single_val,Q_join,P_join,he]
  ring

lemma crossed (T : Triad) (r δ : ℝ) (x y : Vec) :
    input T r δ (join x 0) (join 0 y) = 0 := by
  have he (a : Vec) : dot a 0 = 0 := by simp [dot,dotR]
  simp [input,single_val,he]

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

def one := OrthonormalBasis.singleton Unit ℂ

def chart := (standard Boson.axes).prod (standard one)

def threeAxes : Axes chart := Axes.prod _ _ (ordinary Boson.axes) (ordinary one)

def wire (κ η : ℝ) := (channel (Strength.H κ) Boson.axes Boson.axes).prod
    (channel (loss η) one one)

theorem loss_valid (h : 0 < η) (h' : η < 1) : (loss η).CP :=
  (Phase.cp_iff h.le).mpr (by rw [abs_of_nonneg (sub_nonneg.mpr h'.le)])

theorem wire_valid (hk : 0 < κ) (h : 0 < η) (h' : η < 1) : (wire κ η).Valid :=
  (valid _ _ _ (Strength.cp hk)).prod (valid _ _ _ (loss_valid h h'))

theorem physical_device (hk : 0 < κ) (h : 0 < η) (h' : η < 1) :
    ∃! L, Acts chart chart (device κ η) L := by
  unfold chart device
  simp_rw [box_action]
  exact channel_exists _ _ (wire_valid hk h h')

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

variable {l r s h d : ℝ}

abbrev Labels := (Fin 2 ⊕ Fin 2) ⊕ (Unit ⊕ Unit)
def path (x : Labels) : Three := WithLp.toLp 2
  (((modes Boson.axes).prod (modes one)).line x 1)

lemma axis_path (x : Labels) : threeAxes.axis x = path x := by
  apply chart.test.injective
  exact ((congrArg (fun z => chart.test z) (one_smul ℝ (threeAxes.axis x))).symm.trans
    (threeAxes.coord x 1).symm)

lemma first (i : Fin 2) :
    path (.inl (.inl i)) = pair (Boson.axes i) 0 ∧
    path (.inl (.inr i)) = pair (Complex.I • Boson.axes i) 0 := by
  change pair ((1:ℝ) • Boson.axes i) (0:ℂ) = _ ∧
    pair ((1:ℝ) • (Complex.I • Boson.axes i)) (0:ℂ) = _
  rw [one_smul,one_smul]
  exact ⟨rfl,rfl⟩

lemma third (i : Unit) :
    path (.inr (.inl i)) = pair 0 1 ∧ path (.inr (.inr i)) = pair 0 Complex.I := by
  change pair (0:Fixed.Modes) ((1:ℝ) • one i) = _ ∧
    pair (0:Fixed.Modes) ((1:ℝ) • (Complex.I • one i)) = _
  simp [one]

def sumAxis (R : Cross Three) := ∑ i : Labels, R (path i) (path i)

lemma single_sum (x : Vec) (a b : ℝ) : sumAxis (single x a b) = (a+b)*dot x x := by
  simp only [sumAxis,Fintype.sum_sum_type,Fintype.sum_unique,Fin.sum_univ_two,
    (first _).1,(first _).2,(third _).1,(third _).2,single_val]
  simp [Q,P,Williamson.pair,dot,dotR,Fixed.q,Fixed.p,Boson.axes,EuclideanSpace.basisFun_apply]
  ring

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

variable {l r s h d : ℝ}

lemma sumAxis_add (R S : Cross Three) : sumAxis (R+S) = sumAxis R + sumAxis S := by
  simp [sumAxis,LinearMap.add_apply,Finset.sum_add_distrib]

lemma three_energy (W : Cross Three) : energy chart threeAxes W 0 = (sumAxis W - 6)/4 := by
  change (∑ i : Labels, (W (threeAxes.axis i) (threeAxes.axis i) +
    (0 : Three →ₗ[ℝ] ℝ) (threeAxes.axis i)^2 - 1)/4) = _
  simp only [axis_path,LinearMap.zero_apply,zero_pow (by decide : 2 ≠ 0),add_zero,
    ← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    sumAxis]
  norm_num [Labels]

theorem input_energy (T : Triad) (r δ : ℝ) :
    energy chart threeAxes (input T r δ) 0 = (3*r+3*r⁻¹+δ-6)/4 := by
  rw [three_energy,input,sumAxis_add,sumAxis_add,single_sum,single_sum,single_sum,
    T.uu,T.vv,T.ww]
  ring

theorem input_state (T : Triad) (hr : 0 < r) {δ : ℝ} (hd : 0 ≤ δ) :
    ∃! ρ, HasGaussian chart (input T r δ) 0 ρ ∧
      chart.Mean ρ ((3*r+3*r⁻¹+δ-6)/4) := by
  obtain ⟨ρ,hρ,hu⟩ := gaussian_exists chart (input_physical T hr hd) 0
  refine ⟨ρ,⟨hρ,?_⟩,fun σ hσ => hu σ hσ.1⟩
  rw [← input_energy T]
  exact gaussian_energy _ hρ _

def exampleInput (T : Triad) (r : ℝ) := input T r (r - r⁻¹)

lemma thermal_parameter (hr : 1 ≤ r) : 0 ≤ r - r⁻¹ :=
  sub_nonneg.mpr ((inv_le_one_of_one_le₀ hr).trans hr)

theorem example_state (T : Triad) (hr : 1 ≤ r) :
    ∃! ρ, HasGaussian chart (exampleInput T r) 0 ρ ∧
      chart.Mean ρ (r - 3/2 + 1/(2*r)) := by
  rw [show r - 3/2 + 1/(2*r) = (3*r+3*r⁻¹+(r-r⁻¹)-6)/4 by ring]
  exact input_state T (by linarith) (thermal_parameter hr)

end GaussianActivation.Loss

end
