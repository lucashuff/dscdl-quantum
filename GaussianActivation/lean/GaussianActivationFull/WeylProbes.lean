module

public import GaussianActivationFull.SeparableWitness

@[expose] public section
noncomputable section

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (N : Gaussian A B) (e : I → A) (u : J → B)
    {T : Channel (standard e).Space (standard u).Space}


def centered (x : B) : Op (standard u).Space :=
  Complex.exp (-(N.d x:ℂ)*Complex.I) • ((standard u).weyl.W x).toContinuousLinearMap

def response (x : B) :=
  Complex.exp (-N.Y x x/2) • (standard e).ket (N.M x)

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
lemma response_val (h : IsAction (standard e) (standard u) (channel N e u) T.T)
    (x : B) (w : (standard e).Space) :
    (T.T (pure w ((standard e).ket 0))).val (centered N u x) =
      ⟪w,response N e x⟫_ℂ := by
  rw [centered,map_smul,smul_eq_mul]
  change _ * (standard u).symbol (T.T _) x = _
  rw [h]
  erw [Boson.action N e u _ x]
  have hw : (standard e).symbol (pure w ((standard e).ket 0)) (N.M x) =
      ⟪w,(standard e).ket (N.M x)⟫_ℂ := by
    rw [← (standard e).generate (N.M x)]
    exact pure_eval _ _ ((standard e).weyl.W (N.M x)).toContinuousLinearMap
  rw [hw,← mul_assoc,← Complex.exp_add,response,inner_smul_right]
  congr 2
  ring

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
lemma centered_pair (x y : B) (v w : (standard u).Space) :
    ⟪centered N u x v,centered N u y w⟫_ℂ =
    Complex.exp ((N.d x:ℂ)*Complex.I - (N.d y:ℂ)*Complex.I +
      skew (Form.vacuum B) x y) * ⟪v,(standard u).weyl.W (y-x) w⟫_ℂ := by
  rw [centered,centered,_root_.smul_apply,_root_.smul_apply,
    LinearIsometry.coe_toContinuousLinearMap,LinearIsometry.coe_toContinuousLinearMap]
  rw [inner_smul_left,inner_smul_right,(standard u).weyl.pairing (standard u).law x y v w]
  change _ * (_ * (Complex.exp (skew (Form.vacuum B) x y) * _)) = _
  rw [← Complex.exp_conj,map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I,
    ← mul_assoc,← mul_assoc,← Complex.exp_add,← Complex.exp_add]
  congr 2
  ring

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (N : Gaussian A B) (e : I → A) (u : J → B)
    {T : Channel (standard e).Space (standard u).Space}


omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
lemma centered_adj (x : B) (v w : (standard u).Space) :
    ⟪centered N u x v,w⟫_ℂ = ⟪v,centered N u (-x) w⟫_ℂ := by
  have h := centered_pair N u x 0 v w
  have hz (w : (standard u).Space) : centered N u 0 w = w := by
    simp only [centered,map_zero,Complex.ofReal_zero,neg_zero,zero_mul,Complex.exp_zero,one_smul,
      LinearIsometry.coe_toContinuousLinearMap]
    exact (standard u).weyl.zero _
  rw [hz,map_zero,Complex.ofReal_zero,zero_mul,sub_zero,zero_sub,skew] at h
  rw [h,centered,_root_.smul_apply,inner_smul_right]
  simp only [Form.zero_left,Form.zero_right,sub_zero,zero_div,add_zero,map_neg,Complex.ofReal_neg,neg_neg]
  rfl

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
lemma reflected_corr (x y : B) :
    ⟪response N e x,response N e y⟫_ℂ =
      Complex.exp (N.V x y - N.C x x/2 - N.C y y/2) := by
  have hk : ⟪(standard e).ket (N.M x),(standard e).ket (N.M y)⟫_ℂ = coh (N.M x) (N.M y) :=
    (standard e).ket_overlap _ _
  rw [response,response,inner_smul_left,inner_smul_right,hk,coh,Form.corr,← Complex.exp_conj,
    map_div₀,map_neg,N.Y.herm,map_ofNat,← Complex.exp_add,← Complex.exp_add,N.C_diag,N.C_diag]
  congr 1
  unfold Form.delta
  change -(N.Y x x)/2+(-(N.Y y y)/2+(N.V x y-N.V x x/2-N.V y y/2)) = _
  ring

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (N : Gaussian A B) (e : I → A) (u : J → B)
    {T : Channel (standard e).Space (standard u).Space}


omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
lemma centered_product (x y : B) :
    (centered N u x).adjoint.comp (centered N u y) =
      Complex.exp ((N.d x:ℂ)*Complex.I - (N.d y:ℂ)*Complex.I +
        skew (Form.vacuum B) x y) • ((standard u).weyl.W (y-x)).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,_root_.smul_apply,
    inner_smul_right]
  exact centered_pair N u x y v w

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
lemma observed_corr (h : IsAction (standard e) (standard u) (channel N e u) T.T) (x y : B) :
    (T.T (standard e).vacuum).val ((centered N u x).adjoint.comp (centered N u y)) =
      Complex.exp (N.C x y - N.C x x/2 - N.C y y/2) := by
  rw [centered_product,map_smul,smul_eq_mul]
  change _ * (standard u).symbol (T.T _) (y-x) = _
  rw [h]
  erw [Boson.action N e u _ (y-x)]
  have hv (z : A) : (standard e).symbol (standard e).vacuum z =
      Complex.exp (-(Form.vacuum A) z z/2) := by
    rw [← Chart.gaussian_ip]
    exact (pure_eval _ _ ((standard e).weyl.W z).toContinuousLinearMap).trans
      ((standard e).vac_eval z)
  rw [hv,← Complex.exp_add,← Complex.exp_add]
  have hs : skew (Form.vacuum B) x y = skew N.C x y := by
    rw [skew_im,skew_im,N.C_im]; rfl
  congr 1
  rw [hs,map_sub N.d,Complex.ofReal_sub]
  change _ + (-N.Y (y-x) (y-x)/2 + _ + -N.V (y-x) (y-x)/2) = _
  have hz := N.C_diag (y-x)
  rw [show N.Y (y-x) (y-x) = N.C (y-x) (y-x) - N.V (y-x) (y-x) by rw [hz,add_sub_cancel_right]]
  simp only [skew,Form.sub,Form.sub_right]
  ring

end GaussianActivation.Oscillator

namespace GaussianActivation.Oscillator
open Boson Tensor InnerProductSpace Matrix Filter
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

variable {A B I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℝ B]
    (N : Gaussian A B) (e : I → A) (u : J → B)
    {T : Channel (standard e).Space (standard u).Space}


def sineOp (x : B) := centered N u x - centered N u (-x)
def oddVector (x : B) := response N e x - response N e (-x)

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
lemma sine_imaginary (x : B) (v : (standard u).Space) :
    conj ⟪v,sineOp N u x v⟫_ℂ = -⟪v,sineOp N u x v⟫_ℂ := by
  rw [sineOp,_root_.sub_apply,inner_conj_symm,inner_sub_left,
    centered_adj,centered_adj,neg_neg,inner_sub_right]
  abel

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
lemma odd_response (h : IsAction (standard e) (standard u) (channel N e u) T.T)
    (x : B) (w : (standard e).Space) :
    (T.T (pure w ((standard e).ket 0))).val (sineOp N u x) =
      ⟪w,oddVector N e x⟫_ℂ := by
  rw [sineOp,map_sub,oddVector,inner_sub_right,response_val N e u h,response_val N e u h]

def oddKernel (C F : Form B) (x y : B) :=
  2*(Complex.exp (F x y - C x x/2 - C y y/2) -
     Complex.exp (-F x y - C x x/2 - C y y/2))

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
lemma odd_reflected (x y : B) :
    ⟪oddVector N e x,oddVector N e y⟫_ℂ = oddKernel N.C N.V x y := by
  simp only [oddVector,inner_sub_left,inner_sub_right,reflected_corr,Form.neg_left,
    Form.neg_right,neg_neg,oddKernel]
  ring

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
lemma odd_observed (h : IsAction (standard e) (standard u) (channel N e u) T.T)
    (x y : B) :
    (T.T (standard e).vacuum).val ((sineOp N u x).adjoint.comp (sineOp N u y)) =
      oddKernel N.C N.C x y := by
  simp only [sineOp,map_sub,ContinuousLinearMap.comp_sub,ContinuousLinearMap.sub_comp,
    observed_corr N e u h,Form.neg_left,Form.neg_right,neg_neg,oddKernel]
  ring

def samples (C F : Form B) (f : L → B) : Mat L := Matrix.of fun i j => oddKernel C F (f i) (f j)

omit [FiniteDimensional ℝ A] in
lemma eb_probes (h : IsAction (standard e) (standard u) (channel N e u) T.T)
    (hc : N.CP) (hb : EntanglementBreaking T) (f : L → B) :
    Cut (samples N.C N.C f - samples N.C N.V f) (samples N.C N.C f) := by
  let D := sineOp N u ∘ f
  let v := (standard e).ket 0
  let w := oddVector N e ∘ f
  let U := fun i : Option L => incl () (i.elim v (fun k => -w k))
  obtain ⟨_,y,hy,_⟩ := action_linked _ _ (valid N e u hc) h (pack U)
  have h1 : moment D (T.T (pure v v)) = samples N.C N.C f := by
    ext i j
    exact odd_observed N e u h (f i) (f j)
  have h2 : grams w = samples N.C N.V f := by
    ext i j
    exact odd_reflected N e (f i) (f j)
  rw [← h1,← h2]
  refine observed_cut T v D w (fun i => sine_imaginary N u (f i))
    (fun i => odd_response N e u h (f i)) y ?_ (hb _ _ hy)
  intro i j
  simpa only [cut_pack,U,pure] using hy i j

end GaussianActivation.Oscillator

end
