module

public import GaussianActivationFull.DeterminantLimit

@[expose] public section
noncomputable section

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

open Strength
variable {r δ t : ℝ}

open Matrix

def planeForm (G y A H R h n δ t : ℝ) : M3 :=
  !![G*h^2+y*n^2,(y-G)*h*n,t*(h*H-n*R);
     (y-G)*h*n,G*n^2+y*h^2+δ,t*(-n*H-h*R);
     t*(h*H-n*R),t*(-n*H-h*R),A]

lemma plane_det (G y A H R h n δ t : ℝ) :
    det (planeForm G y A H R h n δ t) =
    (h^2+n^2)^2*(G*y*A-t^2*(y*H^2+G*R^2)) +
      δ*((G*h^2+y*n^2)*A-t^2*(h*H-n*R)^2) := by
  rw [det_fin_three]
  simp [planeForm]
  ring

structure Aligned (D : Data) (l : ℝ) : Prop where
  axis : D.a = 1 - D.m*l
  angle : D.b^2 = D.m^2*(1-l^2)
  last : D.k = 1 + D.f

def corner (D : Data) (l : ℝ) := (D.m+D.f*l)/(1+l)
def transverse (D : Data) (l : ℝ) := (D.m*l+D.f)/(1+l)
def mixedPair (D : Data) (l s : ℝ) := ((D.m*l+D.f)*l-D.b*s)/(1+l)

lemma y_dot (D : Data) (x y : Vec) :
    D.Y x y = D.m * dot x y + (D.f-D.m)*x.2*y.2 := by
  rw [Data.Y,dot]; ring

variable {D : Data} {l s h d : ℝ}

lemma d_val (hd : d^2*(1+l) = 1) : (1+l)⁻¹ = d^2 := by
  have hh : 1+l ≠ 0 := right_ne_zero_of_mul_eq_one hd
  apply mul_right_cancel₀ hh
  rw [inv_mul_cancel₀ hh,hd]

lemma n_sq (hs : s^2 = 1-l^2) (hd : d^2*(1+l) = 1) :
    (s*d)^2 = 1-l := by
  rw [mul_pow,hs]
  linear_combination (1-l)*hd

lemma corner_id (D : Data) (hs : s^2 = 1-l^2) (hh : h^2 = l) (hd : d^2*(1+l) = 1) :
    transverse D l*h^2 + D.m*(s*d)^2 = corner D l := by
  rw [hh,n_sq hs hd,corner,transverse,div_eq_mul_inv,div_eq_mul_inv,d_val hd]
  linear_combination D.m*(l-1)*hd

lemma angle_id (e : Aligned D l) (hh : h^2 = l) (hd : d^2*(1+l) = 1) :
    D.m*(transverse D l*h)^2 + transverse D l*(D.b*d)^2 =
      transverse D l * D.m * corner D l := by
  rw [mul_pow,mul_pow,hh,e.angle,corner,transverse,div_eq_mul_inv,div_eq_mul_inv,d_val hd]
  ring

lemma y_diag (D : Data) (hs : s^2 = 1-l^2) (hh : h^2 = l) (hd : d^2*(1+l) = 1) :
    let T := triad hs hh hd
    D.Y T.u T.u = corner D l ∧ D.Y T.v T.v = corner D l ∧
    D.Y T.w T.w = transverse D l*(s*d)^2 + D.m*h^2 := by
  intro T
  rw [y_dot,y_dot,y_dot,T.uu,T.vv,T.ww]
  have h₁ : D.m * 1 + (D.f-D.m)*(d*h)*(d*h) = corner D l := by
    rw [corner,div_eq_mul_inv,d_val hd]
    linear_combination (D.f-D.m)*d^2*hh - D.m*hd
  refine ⟨h₁,h₁,?_⟩
  change D.m * 1 + (D.f-D.m)*(-(d^2*s))*(-(d^2*s)) = _
  rw [n_sq hs hd,hh,transverse,div_eq_mul_inv,d_val hd]
  have he : (d^2*s)^2 = (1-l)*d^2 := by
    rw [← n_sq hs hd]
    ring
  linear_combination (D.f-D.m)*he + D.m*(l-1)*hd

lemma y_uw (D : Data) (hs : s^2 = 1-l^2) (hh : h^2 = l) (hd : d^2*(1+l) = 1) :
    D.Y (triad hs hh hd).u (triad hs hh hd).w =
      (D.m-transverse D l)*h*(s*d) := by
  rw [y_dot,(triad hs hh hd).uw,transverse,div_eq_mul_inv,d_val hd]
  change D.m*0 + (D.f-D.m)*(d*h)*(-(d^2*s)) = _
  linear_combination D.m*h*s*d*hd

lemma l_uv (e : Aligned D l) (hs : s^2 = 1-l^2) (hh : h^2 = l) (hd : d^2*(1+l) = 1) :
    D.L (triad hs hh hd).u (triad hs hh hd).v =
      h*(transverse D l*h) - (s*d)*(D.b*d) := by
  simp only [triad,vec,Data.L,dotR,rot,e.axis,e.last,transverse,div_eq_mul_inv,d_val hd]
  linear_combination (1-D.m*l)*d^2*hh

lemma l_wv (e : Aligned D l) (hs : s^2 = 1-l^2) (hh : h^2 = l) (hd : d^2*(1+l) = 1) :
    D.L (triad hs hh hd).w (triad hs hh hd).v =
      -(s*d)*(transverse D l*h) - h*(D.b*d) := by
  simp only [triad,vec,Data.L,dotR,rot,e.axis,e.last,transverse,div_eq_mul_inv,d_val hd]
  linear_combination -D.b*h*d*hd

lemma plane_eq (e : Aligned D l) (hs : s^2 = 1-l^2) (hh : h^2 = l) (hd : d^2*(1+l) = 1)
    (δ t : ℝ) :
    compressed (triad hs hh hd) D δ t = planeForm (transverse D l) D.m (corner D l)
      (transverse D l*h) (D.b*d) h (s*d) δ t := by
  have he (x y : Vec) : D.Y y x = D.Y x y := by rw [Data.Y,Data.Y,dotR_comm y.1]; ring
  have ey := y_diag D hs hh hd
  let T := triad hs hh hd
  rw [compressed,he T.u T.w,ey.1,ey.2.1,ey.2.2,y_uw D,l_uv e,l_wv e,planeForm]
  simp only [corner_id D hs hh hd]

end GaussianActivation.Loss

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

open Strength
variable {r δ t : ℝ}

open Matrix

variable {D : Data} {l s h d : ℝ}

lemma unscaled_compressed (e : Aligned D l) (hs : s^2 = 1-l^2) (hh : h^2 = l)
    (hd : d^2*(1+l) = 1) (δ t : ℝ) :
    det (compressed (triad hs hh hd) D δ t) =
      (transverse D l * D.m * corner D l)*(1-t^2) +
      δ*(corner D l ^ 2 - t^2 * mixedPair D l s ^ 2) := by
  have hn : h^2+(s*d)^2=1 := by rw [hh,n_sq hs hd]; ring
  have hc : h*(transverse D l*h) - s*d*(D.b*d) = mixedPair D l s := by
    rw [transverse,mixedPair,div_eq_mul_inv,div_eq_mul_inv,d_val hd]
    linear_combination (D.m*l+D.f)*d^2*hh
  rw [plane_eq e hs hh hd,plane_det,hn,angle_id e hh hd,corner_id D hs hh hd,hc]
  ring

def gainDet (D : Data) := (D.a^2+D.b^2)*D.k

def determinantLimit (D : Data) (l s δ t : ℝ) :=
  ((transverse D l * D.m * corner D l)*(1-t^2) +
      δ*(corner D l ^ 2 - t^2 * mixedPair D l s ^ 2))/(gainDet D)^2

end GaussianActivation.Loss

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

open Strength
variable {r δ t : ℝ}



lemma mass_large (hk : 0 < κ) : 1 < Strength.mass κ := by
  nlinarith [Strength.mass_pos κ,Strength.mass_sq κ]

def chosen (κ : ℝ) := (Strength.mass κ)⁻¹

def sine (κ : ℝ) := κ/Strength.mass κ

lemma chosen_pos (κ : ℝ) : 0 < chosen κ := inv_pos.mpr (Strength.mass_pos κ)

lemma chosen_lt (hk : 0 < κ) : chosen κ < 1 := inv_lt_one_of_one_lt₀ (mass_large hk)

lemma sine_sq (κ : ℝ) : (sine κ)^2 = 1 - (chosen κ)^2 := by
  rw [sine,chosen,div_pow,inv_pow,Strength.mass_sq]
  field_simp
  ring

lemma align_b (κ η : ℝ) : Aligned (Bob κ η) (chosen κ) := by
  constructor
  · simp [Bob,chosen,(Strength.mass_pos κ).ne']
  · change κ^2 = (Strength.mass κ)^2 * (1-(chosen κ)^2)
    rw [← sine_sq,sine,div_pow]
    field_simp [(Strength.mass_pos κ).ne']
  rfl

lemma align_c (κ η : ℝ) : Aligned (Other κ η) (chosen κ) := by
  constructor
  · simp only [Other,chosen,← pow_two,inv_pow,Strength.mass_sq]
    field_simp
    ring
  · change (-κ/(Strength.mass κ)^2)^2 = ((Strength.mass κ)⁻¹)^2 * (1-(chosen κ)^2)
    rw [← sine_sq,sine]
    field_simp [(Strength.mass_pos κ).ne']
  rfl

lemma det_B (κ η : ℝ) : gainDet (Bob κ η) = κ^2*(1+odds η) := by simp [gainDet,Bob]

lemma det_C (κ η : ℝ) :
    gainDet (Other κ η) = (κ^2/(Strength.mass κ)^2)*(1+(odds η)⁻¹) := by
  simp only [gainDet,Other,Strength.mass_sq]
  field_simp
  ring

end GaussianActivation.Loss

namespace GaussianActivation.Loss
open GaussianInputs Williamson Short Module Boson
open scoped InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B E F : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {N : Gaussian A B}

variable {κ η : ℝ}

open Strength
variable {r δ t : ℝ}

open Matrix

open Filter
open scoped Topology
variable (T : Triad) (D : Data)

def divided (r δ t : ℝ) := (r⁻¹)^3 * det (pencil6 T D r δ t) / (gainDet D)^2

lemma divided_eq {M Z : Three →ₗ[ℝ] Three} (g : UnitGain D M Z) (hg : gainDet D ≠ 0)
    (hr : 0 < r) (hd : 0 ≤ δ)
    (hw : Covers (output M Z (input T r δ)) (omega Three)) (t : ℝ) :
    divided T D r δ t = (r⁻¹)^3 * discriminant hw t := by
  have he := reduced_determinant g (list T) (input_physical T hr hd).1 (crossed T r δ) hw t
  rw [rotated_det] at he
  change det (pencil6 T D r δ t) = (gainDet D)^2 * discriminant hw t at he
  rw [divided,he]
  field_simp

lemma divided_limit {l s h d : ℝ} (e : Aligned D l) (hs : s^2 = 1-l^2) (hh : h^2 = l)
    (hd : d^2*(1+l) = 1) (δ t : ℝ) :
    Tendsto (fun r : ℝ => divided (triad hs hh hd) D r δ t)
      atTop (𝓝 (determinantLimit D l s δ t)) := by
  have ht := limit_det (triad hs hh hd) D δ t
  rw [unscaled_compressed e] at ht
  exact ht.div_const _

end GaussianActivation.Loss

end
